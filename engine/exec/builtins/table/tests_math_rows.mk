// Why: Math constant properties in Props must match the exact IEEE-754 f64 values specified by ECMA-262 21.3.1.
//
// What: Unit test checking E, LN10, LN2, LOG10E, LOG2E, PI, SQRT1_2, and SQRT2 in Props.
//
// How: Scans Props for fixed Number rows on IntrinsicId.Math and compares bit-for-bit against ECMA-262 constants.

import oct_object.realm

/// The Number of row `name` on %Math%, or NaN when the table has no such Number row.
MathRow(name: str): f64 {
    for row in Props {
        if row.holder == realm.IntrinsicId.Math && row.prop.attrs == AttrFixed {
            if n_str := row.prop.key.NameStr() {
                if n_str == name {
                    match row.prop.value {
                        .Number(n) {
                            return n
                        }
                        _ {}
                    }
                }
            }
        }
    }
    return 0.0 / 0.0
}

test "L1-76 Math value properties are fixed rows with the specification's constants" {
    Assert(MathRow("E") == 2.718281828459045)
    Assert(MathRow("LN10") == 2.302585092994046)
    Assert(MathRow("LN2") == 0.6931471805599453)
    Assert(MathRow("LOG10E") == 0.4342944819032518)
    Assert(MathRow("LOG2E") == 1.4426950408889634)
    Assert(MathRow("PI") == 3.141592653589793)
    Assert(MathRow("SQRT1_2") == 0.7071067811865476)
    Assert(MathRow("SQRT2") == 1.4142135623730951)
}
