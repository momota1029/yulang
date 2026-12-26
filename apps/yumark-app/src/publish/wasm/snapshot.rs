//! Only linear memory may differ from a freshly instantiated module.
//! Reject a new code generator that would require more state to resume.
use anyhow::{Context, Result, bail, ensure};
use wasmi::{Config, Engine, Instance, Module, Store};
use wasmparser::{ExternalKind, Operator, Parser, Payload};

pub(super) struct Ready {
    pub image: Vec<u8>,
    pub results: Vec<Vec<(usize, String)>>,
}

pub(super) fn prepare(
    wasm: &[u8],
    source: &str,
    expected: &str,
    presets: &[super::Draft],
) -> Result<Ready> {
    check_module(wasm)?;
    let mut config = Config::default();
    config
        .set_max_recursion_depth(8192)
        .set_max_stack_height(16 << 20);
    let engine = Engine::new(&config);
    let module = Module::new(&engine, wasm)?;
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &module, &[])?;
    let stack = instance
        .get_global(&store, "__stack_pointer")
        .context("missing stack pointer")?;
    let top = stack.get(&store).i32().context("expected a wasm32 stack")?;
    let bound = |name| instance.get_global(&store, name)?.get(&store).i32();
    ensure!(
        bound("__stack_low") == Some(0) && bound("__stack_high") == Some(top),
        "expected the reserved stack at the beginning of memory"
    );
    let stack_end = usize::try_from(top)?;
    let memory = instance
        .get_memory(&store, "memory")
        .context("missing memory")?;
    let buffer = instance.get_typed_func::<u32, u32>(&store, "yumark_buffer")?;
    let initialize = instance.get_typed_func::<(), u32>(&store, "yumark_prepare")?;
    let dispatch = instance.get_typed_func::<(), u32>(&store, "yumark_dispatch")?;

    // No stack frames survive a return to the host. Exclude that
    // scratch space both from the copy here and from the published data.
    let initial = memory
        .data(&store)
        .get(stack_end..)
        .context("stack exceeds memory")?
        .to_vec();
    let addr = buffer.call(&mut store, source.len().try_into()?)?;
    memory.write(&mut store, addr as usize, source.as_bytes())?;
    let len = initialize
        .call(&mut store, ())
        .context("preparing the Wasm app")?;
    let addr = buffer.call(&mut store, len)? as usize;
    let bytes = memory.data(&store);
    ensure!(
        bytes.get(addr..).and_then(|b| b.get(..len as usize)) == Some(expected.as_bytes()),
        "Wasm and native initial screens do not agree"
    );
    ensure!(
        stack.get(&store).i32() == Some(top),
        "Wasm stack did not unwind"
    );
    // Save the pristine image BEFORE trying any preset. The browser
    // starts with the original data even if the publisher sampled edits.
    let image = changes(stack_end, &initial, bytes)?;
    let mut results = Vec::with_capacity(presets.len());
    for (index, draft) in presets.iter().enumerate() {
        // Every numeric field is sent, not just differences from print.
        // Only never-edited text fields are omitted throughout this loop.
        let input = serde_json::to_vec(draft)?;
        let addr = buffer.call(&mut store, input.len().try_into()?)?;
        memory.write(&mut store, addr as usize, &input)?;
        let len = dispatch
            .call(&mut store, ())
            .with_context(|| format!("render preset {}", index + 1))?;
        let addr = buffer.call(&mut store, len)? as usize;
        let reply = memory
            .data(&store)
            .get(addr..)
            .and_then(|b| b.get(..len as usize))
            .context("invalid preset response")?;
        #[derive(serde::Deserialize)]
        #[serde(untagged)]
        enum Reply {
            Changes(Vec<(usize, String)>),
            Failure { error: String },
        }
        match serde_json::from_slice(reply)? {
            Reply::Changes(changes) => results.push(changes),
            Reply::Failure { error } => bail!("preset {}: {error}", index + 1),
        }
    }
    Ok(Ready { image, results })
}

fn check_module(wasm: &[u8]) -> Result<()> {
    let mut mutable = Vec::new();
    let mut stack = None;
    for item in Parser::new(0).parse_all(wasm) {
        match item? {
            Payload::ImportSection(section) => {
                ensure!(section.count() == 0, "unexpected Wasm imports")
            }
            Payload::StartSection { .. } => bail!("unexpected Wasm start function"),
            Payload::MemorySection(section) => {
                ensure!(section.count() == 1, "expected one Wasm memory");
                for memory in section {
                    let ty = memory?;
                    ensure!(
                        !ty.shared && !ty.memory64 && ty.page_size_log2.is_none(),
                        "expected private wasm32 memory"
                    );
                }
            }
            Payload::GlobalSection(section) => {
                for (index, global) in section.into_iter().enumerate() {
                    if global?.ty.mutable {
                        mutable.push(index as u32);
                    }
                }
            }
            Payload::ExportSection(section) => {
                for export in section {
                    let export = export?;
                    if export.kind == ExternalKind::Global && export.name == "__stack_pointer" {
                        stack = Some(export.index);
                    }
                }
            }
            Payload::CodeSectionEntry(body) => {
                let mut ops = body.get_operators_reader()?;
                while !ops.eof() {
                    match ops.read()? {
                        Operator::TableSet { .. }
                        | Operator::TableGrow { .. }
                        | Operator::TableFill { .. }
                        | Operator::TableCopy { .. }
                        | Operator::TableInit { .. }
                        | Operator::ElemDrop { .. }
                        | Operator::DataDrop { .. } => {
                            bail!("Wasm initialization may change non-memory state")
                        }
                        _ => (),
                    }
                }
            }
            _ => (),
        }
    }
    ensure!(
        mutable == [stack.context("missing exported stack pointer")?],
        "unexpected mutable Wasm globals"
    );
    Ok(())
}

// The first word is the target page count. Subsequent pairs give the
// offset and length of a replacement, followed by its bytes. Merge
// adjacent changed blocks to keep sparse edits cheap even on a large heap.
fn changes(stack_end: usize, before_heap: &[u8], after: &[u8]) -> Result<Vec<u8>> {
    const BLOCK: usize = 256;
    ensure!(stack_end.is_multiple_of(BLOCK), "unaligned stack boundary");
    let mut bytes = Vec::new();
    bytes.extend(u32::try_from(after.len() / 65536)?.to_le_bytes());
    let mut run = None;
    let mut emit = |start: usize, end: usize| -> Result<()> {
        bytes.extend(u32::try_from(start)?.to_le_bytes());
        bytes.extend(u32::try_from(end - start)?.to_le_bytes());
        bytes.extend_from_slice(&after[start..end]);
        Ok(())
    };
    for (index, block) in after[stack_end..].chunks(BLOCK).enumerate() {
        let pos = index * BLOCK;
        let offset = stack_end + pos;
        let old = before_heap
            .get(pos..pos + block.len())
            .unwrap_or(&[0; BLOCK]);
        if old != block {
            run.get_or_insert(offset);
        } else if let Some(start) = run.take() {
            emit(start, offset)?;
        }
    }
    if let Some(start) = run {
        emit(start, after.len())?;
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn memory_growth_and_edits_restore_exact_bytes() {
        let mut original = vec![0; 65536];
        original[800] = 9;
        original[15000] = 7;
        let mut changed = original.clone();
        changed.resize(3 * 65536, 0);
        changed[800] = 0;
        changed[65530..65537].fill(10);
        *changed.last_mut().unwrap() = 8;
        let image = changes(0, &original, &changed).unwrap();
        let word =
            |offset| u32::from_le_bytes(image[offset..offset + 4].try_into().unwrap()) as usize;
        original.resize(word(0) * 65536, 0);
        let mut p = 4;
        while p < image.len() {
            let (at, len) = (word(p), word(p + 4));
            p += 8;
            original[at..at + len].copy_from_slice(&image[p..p + len]);
            p += len;
        }
        assert_eq!(original, changed);
        assert_eq!(changes(0, &changed, &changed).unwrap(), 3_u32.to_le_bytes());
        assert!(image.len() < 2048);
    }

    #[test]
    fn unwound_stack_is_not_published_and_heap_offsets_are_absolute() {
        let stack_end = 65536;
        let mut changed = vec![0; 2 * stack_end];
        changed[stack_end - 1] = 7;
        let before = &vec![0; stack_end];
        assert_eq!(
            changes(stack_end, before, &changed).unwrap(),
            2_u32.to_le_bytes()
        );
        changed[stack_end] = 9;
        let data = changes(stack_end, before, &changed).unwrap();
        assert_eq!(&data[4..8], &65536_u32.to_le_bytes());
        assert_eq!(data[12], 9);
        assert_eq!(data.len(), 12 + 256);
    }
}
