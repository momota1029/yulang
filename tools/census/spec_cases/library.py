"""Chapters 7–9. The signature comments supply the expected public types."""
from .effects import ASK, IO

READ = '''error io_err:
    not_found str
    denied str
my read_text path = if path == "bad": io_err::not_found path else: "read"
'''


def cases(book):
    ch = book.chapter('07')
    for anchor in ['our apply', 'our twice', 'our named']:
        entry = ch(anchor)
        signatures = tuple(f"{line.split()[1].split('(')[0]}: {comment.removeprefix('// ')}"
                           for line, comment in zip(entry.code.splitlines()[::2],
                                                    entry.code.splitlines()[1::2], strict=True))
        entry.add(before=ASK if '[ask]' in entry.code else '', types=signatures)
    ch('my compose(').add(before=IO+'\nmy x = 1')

    ch = book.chapter('08')
    ch('my read_text_or_label').run('(missing)\nread\n', before=READ,
        after='say: read_text_or_label "bad"\nsay: read_text_or_label "ok"')
    ch('my missing path').run('caught\n', before=READ,
        after='catch missing "lost": io_err::not_found _, _ -> say "caught"')
    ch('my wrapped').roots('"read"', before=READ+'my path = "ok"')
    parse = ('error parse_err:\n    invalid str\n'
             'my parse_json s = if s == "": parse_err::invalid s else: s')
    ch('my read_and_parse').run('ok "read"\nerr file(not_found "bad")\nerr parse(invalid "")\n',
        before=READ.replace('else: "read"', 'else: path') + parse,
        after='say: app_err::wrap (read_and_parse "read")\n'
              'say: app_err::wrap (read_and_parse "bad")\n'
              'say: app_err::wrap (read_and_parse "")')
    ch('if fork()').run('A1\nB1\nA2\nB2\n')
    ch('pub enum value').add(after='my n = value::object [("n",value::number "0.10")]')

    ch = book.chapter('09')
    ch('my request').run('item\nno match\n', after='say: request "GET item"\nsay: request "POST"')
    ch('case req').roots('"42"', before='my req = {method:"GET",path:"/users/42"}\nmy user_page id = id',
                         after='    _ -> "no match"')
    short = ch('~":method /')
    short.roots('("GET", "users", "42/edit")', part=short.code.splitlines()[0],
                prefix='case "GET /users/42/edit":\n    ', suffix=' -> (method,resource,tail)',
                after='    _ -> ("","","")')
    ch('rule { left').roots('"a/b"', before='my source = "a:b"')
    ch('my assignment').run('name/alice/;rest\n', before='use std::text::parse::*')
