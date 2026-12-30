# Mixed nominal value arguments

A direct named structure can have fixed and open type arguments in one
annotation. The same variable is shared across a complete signature, while
the fixed fields retain their normal conversion and binding checks.

The cases exercise projection, result construction, fixed-field widening,
a lexical reference homonym, linked nominal ownership, and dormant rigid
signature rejection. They do not claim arbitrary nested or higher-order
nominal applications. The CLI records both public types and actual results;
the Playground repeats the cases and checks an edit and restoration.

```sh
python3 notes/verification/mixed-nominal-arguments/check.py /path/to/yuami --before /path/to/base/yuami
node notes/verification/mixed-nominal-arguments/check-playground.mjs "$PWD"
```
