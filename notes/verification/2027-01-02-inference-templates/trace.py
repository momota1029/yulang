"""Capture operands before the mutation, retaining ordering and separate ID spaces."""
from scopes import here, path, wrap, replace, scopes


def append(name, file):
    with path(name).open('a') as f:
        f.write('\n' + (here/file).read_text())


append('', 'trace.rs')
append('source', 'front.rs')
append('graph', 'graph.rs')
append('graph', 'solve.rs')
replace('graph', 'pub(super) struct Graph {', 'pub(super) struct Graph {\n    trace_id: TraceId,')

for name, key, tag in scopes:
    enter = 'let _trace = TemplateScope::start("' + tag + '", format_args!('
    if tag == 'E':
        wrap(name, key, enter + '''
            "{} {} {:?} {} {} {}",
            self.g.trace_branch(), template_id(n), n.kind(), self.g.trace_row(now),
            self.in_arm as u8, self.marker.is_some() as u8));
        self.template_front(n);
        let reply = (|| {''', '''
        })();
        eprintln!("OUT {} {} {}", self.g.trace_branch(),
            reply.map_or_else(|| "-".into(), |p| self.g.trace_slot(p)),
            self.schedule.invalid.is_some() as u8);
        reply''')
    elif tag == 'C':
        wrap(name, key, '''
        let bodies = fs.iter().map(|f| template_id(&f.body).to_string()).collect::<Vec<_>>();
        let flags = [schedule.shape_only, schedule.preview.is_some(), schedule.members_only,
            schedule.reentry.is_some(), !schedule.frozen.is_empty(), d.selections.is_some(),
            d.evidence.is_some(), schedule.requested, schedule.waiting]
            .into_iter().fold(0usize, |bits, b| 2*bits + b as usize);
        let trial_mode = match trial {
            recollect::Trial::Consume => "consume", recollect::Trial::Replaying => "replay",
            recollect::Trial::Preserve => "preserve", recollect::Trial::Failed => "failed",
        };
        ''' + enter + '''"{} {} {} {}", bodies.join(","), lexical.is_some() as u8, flags, trial_mode));
        let answer = (|| {''', '''
        })();
        eprintln!("OUT {}", match &answer {
            Some(Ok(Component::Exported(_))) => "export",
            Some(Ok(Component::LocalLayouts)) => "layouts",
            Some(Err(_)) => "error",
            None => "stop",
        });
        answer''')
    elif tag == 'S':
        wrap(name, key, enter + '''"{} {}", self.trace_branch(), parent.is_some() as u8));
        self.template_snapshot("in");
        let answer = (|| {''', '''
        })();
        self.template_snapshot("out");
        eprintln!("OUT {} {:?}", self.trace_branch(), answer);
        answer''')
    else:
        wrap(name, key, enter + '""));')

replace('defaults', '        self.enter_module(&call.site);', '''        eprintln!("OMIT {} {} {}",call.input,call.result,insert as u8);
        self.enter_module(&call.site);''')


def op(args, g='self'):
    return 'if RECORD_EXPR.get() { '+g+'.trace_op(format_args!('+args+')); }'


def enter(key, args, name='graph', g='self'):
    wrap(name, key+'(' + ('&mut self' if key=='alternative' else ''), op(args, g))


enter('port', '"P p{}",self.ports.len()')
enter('row', '"R r{}",self.rows.len()')
replace('graph', 'self.rows.pop_empty();', op('"pop r{row}"') + ' self.rows.pop_empty();')
enter('literal', '"literal b{}",template_mask(x)')
enter('number', '"number {b:?}"')
for tag in ['supply','require','annotate']:
    enter(tag, '"'+tag+' {} b{}",self.trace_slot(i),template_mask(b)')
for tag in ['flow','alternative','include','forward']:
    kind = 'row' if tag in ('include','forward') else 'slot'
    enter(tag, f'"{tag} {{}} {{}}",self.trace_{kind}(from),self.trace_{kind}(to)',
          'defaults' if tag == 'alternative' else 'graph')
enter('emit', '"emit {} {} {}",self.trace_row(to),op.parent,op.op')
enter('install_arrow', '"arrow {} {} {} {}",self.trace_slot(i),self.trace_slot(a.input),self.trace_slot(a.output),self.trace_row(a.latent)')
enter('join_values', '"join {} {}",self.trace_slot(left),self.trace_slot(right)')
enter('apply_stage', '''"call {} {} {} {}",self.trace_target(f),self.trace_slot(x),
    arg.map_or_else(|| "-".into(),|i|self.trace_row(i)),self.trace_row(now)''')
enter('bind_list', '"list {} {} {}",self.trace_slot(id),self.trace_slot(center),provided as u8', 'graph/lists')
enter('insert_variant', '"variant {} {} {:?}",self.trace_slot(id),self.trace_slot(variant.1),variant.0.owner', 'graph/flags')
enter('insert_product', '"product {} {}",self.trace_slot(id),fields.len()', 'graph/flags')
enter('request', '"request {} {} {op:?}",self.trace_slot(carrier),self.trace_slot(result)', 'graph/operators')
enter('comparison', '"compare {} {} {}",self.trace_slot(a),self.trace_slot(b),matches!(kind, Comparison::Equality) as u8', 'graph/operators')
enter('structure_bound', '"structure {} {}",self.trace_slot(receiver),self.trace_slot(value)', 'graph/operators')
enter('local_target', '"read {} {}",self.g.trace_slot(p),self.g.trace_row(now)', 'source', 'self.g')
enter('infix_result', '"infix {} {} {} {:?}",self.g.trace_slot(a),self.g.trace_slot(b),self.g.trace_row(now),op.method()', 'source','self.g')
replace('source', 'self.g.pending_infix.push(graph::InfixCall {',
        op('"delay {} {} {}",self.g.trace_slot(result),self.g.trace_slot(a),self.g.trace_slot(b)', 'self.g')
        + ' self.g.pending_infix.push(graph::InfixCall {')
replace('graph/direct','self.direct.stages.push((self.ports.len(), a));',
        op('"D d{index} {} {} {}",self.trace_slot(a.input),self.trace_target(a.output),self.trace_row(a.latent)')
        + ' self.direct.stages.push((self.ports.len(), a));')
with path('graph/flags').open('a') as f:
    f.write('\nuse super::super::RECORD_EXPR;\n')
wrap('graph/flags', 'insert_product(', '''
if RECORD_EXPR.get() {
    for (name, &p) in &fields {
        self.trace_op(format_args!("field {} {} {}",self.trace_slot(id), self.trace_slot(p),
            format!("{name:?}").escape_default()));
    }
}''')
