//! Only the session thread writes packets. The reader can block in stdin
//! while the register machine runs, with bounded buffering in between.
use serde_json::{Value, json};
use std::{
    cell::Cell,
    io::{self, BufRead, Read, Write},
    sync::mpsc::{self, Receiver, TryRecvError},
};

pub struct Connection {
    input: Receiver<io::Result<Value>>,
    sequence: Cell<u32>,
}

impl Connection {
    pub fn open() -> io::Result<Self> {
        let (tx, input) = mpsc::sync_channel(8);
        std::thread::Builder::new()
            .name("dap-input".into())
            .spawn(move || {
                let mut input = io::stdin().lock();
                while let Some(request) = read_request(&mut input).transpose() {
                    let failed = request.is_err();
                    if tx.send(request).is_err() || failed {
                        break;
                    }
                }
            })?;
        Ok(Self {
            input,
            sequence: Cell::new(1),
        })
    }

    pub fn receive(&self) -> io::Result<Option<Value>> {
        self.input.recv().ok().transpose()
    }

    pub fn poll(&self) -> io::Result<Option<Value>> {
        match self.input.try_recv() {
            Ok(request) => request.map(Some),
            Err(TryRecvError::Empty) => Ok(None),
            Err(TryRecvError::Disconnected) => Err(io::ErrorKind::UnexpectedEof.into()),
        }
    }

    pub fn reply(&self, request: &Value, result: Result<Value, String>) -> io::Result<()> {
        let mut message = json!({
            "type":"response", "command":request["command"],
            "request_seq":request["seq"], "success":result.is_ok()
        });
        match result {
            Ok(body) => message["body"] = body,
            Err(error) => message["message"] = json!(error),
        }
        self.send(message)
    }

    pub fn event(&self, name: &str, body: Value) -> io::Result<()> {
        self.send(json!({"type":"event", "event":name, "body":body}))
    }

    fn send(&self, mut message: Value) -> io::Result<()> {
        let seq = self.sequence.get();
        self.sequence.set(seq + 1);
        message["seq"] = json!(seq);
        let body = serde_json::to_vec(&message)?;
        let mut out = io::stdout().lock();
        write!(out, "Content-Length: {}\r\n\r\n", body.len())?;
        out.write_all(&body)?;
        out.flush()
    }
}

pub struct Console<'a>(pub &'a Connection);

impl Write for Console<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let text = std::str::from_utf8(bytes).map_err(io::Error::other)?;
        self.0
            .event("output", json!({"category":"stdout", "output":text}))?;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn read_request(input: &mut impl BufRead) -> io::Result<Option<Value>> {
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, "invalid DAP packet");
    let mut header = input.by_ref().take(8192);
    let mut length = None;
    let mut line = String::new();
    loop {
        line.clear();
        if header.read_line(&mut line)? == 0 {
            return if length.is_none() && header.limit() == 8192 {
                Ok(None)
            } else {
                Err(invalid())
            };
        }
        if line == "\r\n" || line == "\n" {
            break;
        }
        let (key, field) = line.split_once(':').ok_or_else(invalid)?;
        if key.eq_ignore_ascii_case("Content-Length") {
            let size = field.trim().parse::<usize>().map_err(|_| invalid())?;
            if size > 16 * 1024 * 1024 || length.replace(size).is_some() {
                return Err(invalid());
            }
        }
    }
    let mut body = vec![0; length.ok_or_else(invalid)?];
    input.read_exact(&mut body)?;
    let request: Value = serde_json::from_slice(&body)?;
    if request["type"] != "request" || !request["command"].is_string() || !request["seq"].is_u64() {
        return Err(invalid());
    }
    Ok(Some(request))
}
