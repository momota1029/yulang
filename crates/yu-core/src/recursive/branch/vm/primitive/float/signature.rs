// Every operand and the result are binary64. The receiver is operand one.
// Preserve variant order in the private encoding of VM calls.
float_methods! {
    Sqrt  => "sqrt",  1;
    Exp   => "exp",   1;
    Ln    => "ln",    1;
    Pow   => "pow",   2;
    Sin   => "sin",   1;
    Cos   => "cos",   1;
    Tan   => "tan",   1;
    Atan2 => "atan2", 2;
    Abs   => "abs",   1;
    Floor => "floor", 1;
    Ceil  => "ceil",  1;
    Round => "round", 1;
}
