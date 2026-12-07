// WebAssembly Core 2.0 + Tail-Call opcode constants (Section 5.4):
// header/sections, standard 1-byte opcodes (0x00..0xD2), and 0xFC prefixed ops (0..17).
// SIMD128 (`0xFD`) opcodes live in `opcodes_simd.mk`.

// --- Binary Header & Section IDs ---

/// Wasm binary magic bytes `\0asm`.
export const WasmMagic: [4]u8 = [0x00, 0x61, 0x73, 0x6D]

/// Wasm binary version 1 bytes (`1` little-endian u32).
export const WasmVersion1: [4]u8 = [0x01, 0x00, 0x00, 0x00]

/// Custom section id (`0`).
export const SecCustom: u8 = 0

/// Type section id (`1`).
export const SecType: u8 = 1

/// Import section id (`2`).
export const SecImport: u8 = 2

/// Function section id (`3`).
export const SecFunction: u8 = 3

/// Table section id (`4`).
export const SecTable: u8 = 4

/// Memory section id (`5`).
export const SecMemory: u8 = 5

/// Global section id (`6`).
export const SecGlobal: u8 = 6

/// Export section id (`7`).
export const SecExport: u8 = 7

/// Start section id (`8`).
export const SecStart: u8 = 8

/// Element section id (`9`).
export const SecElement: u8 = 9

/// Code section id (`10`).
export const SecCode: u8 = 10

/// Data section id (`11`).
export const SecData: u8 = 11

/// DataCount section id (`12`, ordered between Element and Code).
export const SecDataCount: u8 = 12

// --- Control Instructions (0x00..0x13) ---

/// `unreachable` (`0x00`).
export const OpUnreachable: u8 = 0x00

/// `nop` (`0x01`).
export const OpNop: u8 = 0x01

/// `block bt` (`0x02`).
export const OpBlock: u8 = 0x02

/// `loop bt` (`0x03`).
export const OpLoop: u8 = 0x03

/// `if bt` (`0x04`).
export const OpIf: u8 = 0x04

/// `else` (`0x05`).
export const OpElse: u8 = 0x05

/// `end` (`0x0B`).
export const OpEnd: u8 = 0x0B

/// `br l` (`0x0C`).
export const OpBr: u8 = 0x0C

/// `br_if l` (`0x0D`).
export const OpBrIf: u8 = 0x0D

/// `br_table l* lN` (`0x0E`).
export const OpBrTable: u8 = 0x0E

/// `return` (`0x0F`).
export const OpReturn: u8 = 0x0F

/// `call x` (`0x10`).
export const OpCall: u8 = 0x10

/// `call_indirect y x` (`0x11`).
export const OpCallIndirect: u8 = 0x11

/// `return_call x` (`0x12`, tail-call proposal).
export const OpReturnCall: u8 = 0x12

/// `return_call_indirect y x` (`0x13`, tail-call proposal).
export const OpReturnCallIndirect: u8 = 0x13

// --- Parametric Instructions (0x1A..0x1C) ---

/// `drop` (`0x1A`).
export const OpDrop: u8 = 0x1A

/// `select` untyped polymorphic numeric/vector select (`0x1B`).
export const OpSelect: u8 = 0x1B

/// `select t*` typed select (`0x1C`).
export const OpSelectTyped: u8 = 0x1C

// --- Variable Instructions (0x20..0x24) ---

/// `local.get x` (`0x20`).
export const OpLocalGet: u8 = 0x20

/// `local.set x` (`0x21`).
export const OpLocalSet: u8 = 0x21

/// `local.tee x` (`0x22`).
export const OpLocalTee: u8 = 0x22

/// `global.get x` (`0x23`).
export const OpGlobalGet: u8 = 0x23

/// `global.set x` (`0x24`).
export const OpGlobalSet: u8 = 0x24

// --- Table Instructions (0x25..0x26) ---

/// `table.get x` (`0x25`).
export const OpTableGet: u8 = 0x25

/// `table.set x` (`0x26`).
export const OpTableSet: u8 = 0x26

// --- Memory Instructions (0x28..0x40) ---

/// `i32.load` (`0x28`).
export const OpI32Load: u8 = 0x28

/// `i64.load` (`0x29`).
export const OpI64Load: u8 = 0x29

/// `f32.load` (`0x2A`).
export const OpF32Load: u8 = 0x2A

/// `f64.load` (`0x2B`).
export const OpF64Load: u8 = 0x2B

/// `i32.load8_s` (`0x2C`).
export const OpI32Load8S: u8 = 0x2C

/// `i32.load8_u` (`0x2D`).
export const OpI32Load8U: u8 = 0x2D

/// `i32.load16_s` (`0x2E`).
export const OpI32Load16S: u8 = 0x2E

/// `i32.load16_u` (`0x2F`).
export const OpI32Load16U: u8 = 0x2F

/// `i64.load8_s` (`0x30`).
export const OpI64Load8S: u8 = 0x30

/// `i64.load8_u` (`0x31`).
export const OpI64Load8U: u8 = 0x31

/// `i64.load16_s` (`0x32`).
export const OpI64Load16S: u8 = 0x32

/// `i64.load16_u` (`0x33`).
export const OpI64Load16U: u8 = 0x33

/// `i64.load32_s` (`0x34`).
export const OpI64Load32S: u8 = 0x34

/// `i64.load32_u` (`0x35`).
export const OpI64Load32U: u8 = 0x35

/// `i32.store` (`0x36`).
export const OpI32Store: u8 = 0x36

/// `i64.store` (`0x37`).
export const OpI64Store: u8 = 0x37

/// `f32.store` (`0x38`).
export const OpF32Store: u8 = 0x38

/// `f64.store` (`0x39`).
export const OpF64Store: u8 = 0x39

/// `i32.store8` (`0x3A`).
export const OpI32Store8: u8 = 0x3A

/// `i32.store16` (`0x3B`).
export const OpI32Store16: u8 = 0x3B

/// `i64.store8` (`0x3C`).
export const OpI64Store8: u8 = 0x3C

/// `i64.store16` (`0x3D`).
export const OpI64Store16: u8 = 0x3D

/// `i64.store32` (`0x3E`).
export const OpI64Store32: u8 = 0x3E

/// `memory.size` (`0x3F`).
export const OpMemorySize: u8 = 0x3F

/// `memory.grow` (`0x40`).
export const OpMemoryGrow: u8 = 0x40

// --- Constants (0x41..0x44) ---

/// `i32.const` (`0x41`).
export const OpI32Const: u8 = 0x41

/// `i64.const` (`0x42`).
export const OpI64Const: u8 = 0x42

/// `f32.const` (`0x43`).
export const OpF32Const: u8 = 0x43

/// `f64.const` (`0x44`).
export const OpF64Const: u8 = 0x44

// --- Numeric Comparisons (0x45..0x66) ---

/// `i32.eqz` (`0x45`).
export const OpI32Eqz: u8 = 0x45

/// `i32.eq` (`0x46`).
export const OpI32Eq: u8 = 0x46

/// `i32.ne` (`0x47`).
export const OpI32Ne: u8 = 0x47

/// `i32.lt_s` (`0x48`).
export const OpI32LtS: u8 = 0x48

/// `i32.lt_u` (`0x49`).
export const OpI32LtU: u8 = 0x49

/// `i32.gt_s` (`0x4A`).
export const OpI32GtS: u8 = 0x4A

/// `i32.gt_u` (`0x4B`).
export const OpI32GtU: u8 = 0x4B

/// `i32.le_s` (`0x4C`).
export const OpI32LeS: u8 = 0x4C

/// `i32.le_u` (`0x4D`).
export const OpI32LeU: u8 = 0x4D

/// `i32.ge_s` (`0x4E`).
export const OpI32GeS: u8 = 0x4E

/// `i32.ge_u` (`0x4F`).
export const OpI32GeU: u8 = 0x4F

/// `i64.eqz` (`0x50`).
export const OpI64Eqz: u8 = 0x50

/// `i64.eq` (`0x51`).
export const OpI64Eq: u8 = 0x51

/// `i64.ne` (`0x52`).
export const OpI64Ne: u8 = 0x52

/// `i64.lt_s` (`0x53`).
export const OpI64LtS: u8 = 0x53

/// `i64.lt_u` (`0x54`).
export const OpI64LtU: u8 = 0x54

/// `i64.gt_s` (`0x55`).
export const OpI64GtS: u8 = 0x55

/// `i64.gt_u` (`0x56`).
export const OpI64GtU: u8 = 0x56

/// `i64.le_s` (`0x57`).
export const OpI64LeS: u8 = 0x57

/// `i64.le_u` (`0x58`).
export const OpI64LeU: u8 = 0x58

/// `i64.ge_s` (`0x59`).
export const OpI64GeS: u8 = 0x59

/// `i64.ge_u` (`0x5A`).
export const OpI64GeU: u8 = 0x5A

/// `f32.eq` (`0x5B`).
export const OpF32Eq: u8 = 0x5B

/// `f32.ne` (`0x5C`).
export const OpF32Ne: u8 = 0x5C

/// `f32.lt` (`0x5D`).
export const OpF32Lt: u8 = 0x5D

/// `f32.gt` (`0x5E`).
export const OpF32Gt: u8 = 0x5E

/// `f32.le` (`0x5F`).
export const OpF32Le: u8 = 0x5F

/// `f32.ge` (`0x60`).
export const OpF32Ge: u8 = 0x60

/// `f64.eq` (`0x61`).
export const OpF64Eq: u8 = 0x61

/// `f64.ne` (`0x62`).
export const OpF64Ne: u8 = 0x62

/// `f64.lt` (`0x63`).
export const OpF64Lt: u8 = 0x63

/// `f64.gt` (`0x64`).
export const OpF64Gt: u8 = 0x64

/// `f64.le` (`0x65`).
export const OpF64Le: u8 = 0x65

/// `f64.ge` (`0x66`).
export const OpF64Ge: u8 = 0x66

// --- Numeric Arithmetic (0x67..0xA6) ---

/// `i32.clz` (`0x67`).
export const OpI32Clz: u8 = 0x67

/// `i32.ctz` (`0x68`).
export const OpI32Ctz: u8 = 0x68

/// `i32.popcnt` (`0x69`).
export const OpI32Popcnt: u8 = 0x69

/// `i32.add` (`0x6A`).
export const OpI32Add: u8 = 0x6A

/// `i32.sub` (`0x6B`).
export const OpI32Sub: u8 = 0x6B

/// `i32.mul` (`0x6C`).
export const OpI32Mul: u8 = 0x6C

/// `i32.div_s` (`0x6D`).
export const OpI32DivS: u8 = 0x6D

/// `i32.div_u` (`0x6E`).
export const OpI32DivU: u8 = 0x6E

/// `i32.rem_s` (`0x6F`).
export const OpI32RemS: u8 = 0x6F

/// `i32.rem_u` (`0x70`).
export const OpI32RemU: u8 = 0x70

/// `i32.and` (`0x71`).
export const OpI32And: u8 = 0x71

/// `i32.or` (`0x72`).
export const OpI32Or: u8 = 0x72

/// `i32.xor` (`0x73`).
export const OpI32Xor: u8 = 0x73

/// `i32.shl` (`0x74`).
export const OpI32Shl: u8 = 0x74

/// `i32.shr_s` (`0x75`).
export const OpI32ShrS: u8 = 0x75

/// `i32.shr_u` (`0x76`).
export const OpI32ShrU: u8 = 0x76

/// `i32.rotl` (`0x77`).
export const OpI32Rotl: u8 = 0x77

/// `i32.rotr` (`0x78`).
export const OpI32Rotr: u8 = 0x78

/// `i64.clz` (`0x79`).
export const OpI64Clz: u8 = 0x79

/// `i64.ctz` (`0x7A`).
export const OpI64Ctz: u8 = 0x7A

/// `i64.popcnt` (`0x7B`).
export const OpI64Popcnt: u8 = 0x7B

/// `i64.add` (`0x7C`).
export const OpI64Add: u8 = 0x7C

/// `i64.sub` (`0x7D`).
export const OpI64Sub: u8 = 0x7D

/// `i64.mul` (`0x7E`).
export const OpI64Mul: u8 = 0x7E

/// `i64.div_s` (`0x7F`).
export const OpI64DivS: u8 = 0x7F

/// `i64.div_u` (`0x80`).
export const OpI64DivU: u8 = 0x80

/// `i64.rem_s` (`0x81`).
export const OpI64RemS: u8 = 0x81

/// `i64.rem_u` (`0x82`).
export const OpI64RemU: u8 = 0x82

/// `i64.and` (`0x83`).
export const OpI64And: u8 = 0x83

/// `i64.or` (`0x84`).
export const OpI64Or: u8 = 0x84

/// `i64.xor` (`0x85`).
export const OpI64Xor: u8 = 0x85

/// `i64.shl` (`0x86`).
export const OpI64Shl: u8 = 0x86

/// `i64.shr_s` (`0x87`).
export const OpI64ShrS: u8 = 0x87

/// `i64.shr_u` (`0x88`).
export const OpI64ShrU: u8 = 0x88

/// `i64.rotl` (`0x89`).
export const OpI64Rotl: u8 = 0x89

/// `i64.rotr` (`0x8A`).
export const OpI64Rotr: u8 = 0x8A

/// `f32.abs` (`0x8B`).
export const OpF32Abs: u8 = 0x8B

/// `f32.neg` (`0x8C`).
export const OpF32Neg: u8 = 0x8C

/// `f32.ceil` (`0x8D`).
export const OpF32Ceil: u8 = 0x8D

/// `f32.floor` (`0x8E`).
export const OpF32Floor: u8 = 0x8E

/// `f32.trunc` (`0x8F`).
export const OpF32Trunc: u8 = 0x8F

/// `f32.nearest` (`0x90`).
export const OpF32Nearest: u8 = 0x90

/// `f32.sqrt` (`0x91`).
export const OpF32Sqrt: u8 = 0x91

/// `f32.add` (`0x92`).
export const OpF32Add: u8 = 0x92

/// `f32.sub` (`0x93`).
export const OpF32Sub: u8 = 0x93

/// `f32.mul` (`0x94`).
export const OpF32Mul: u8 = 0x94

/// `f32.div` (`0x95`).
export const OpF32Div: u8 = 0x95

/// `f32.min` (`0x96`).
export const OpF32Min: u8 = 0x96

/// `f32.max` (`0x97`).
export const OpF32Max: u8 = 0x97

/// `f32.copysign` (`0x98`).
export const OpF32Copysign: u8 = 0x98

/// `f64.abs` (`0x99`).
export const OpF64Abs: u8 = 0x99

/// `f64.neg` (`0x9A`).
export const OpF64Neg: u8 = 0x9A

/// `f64.ceil` (`0x9B`).
export const OpF64Ceil: u8 = 0x9B

/// `f64.floor` (`0x9C`).
export const OpF64Floor: u8 = 0x9C

/// `f64.trunc` (`0x9D`).
export const OpF64Trunc: u8 = 0x9D

/// `f64.nearest` (`0x9E`).
export const OpF64Nearest: u8 = 0x9E

/// `f64.sqrt` (`0x9F`).
export const OpF64Sqrt: u8 = 0x9F

/// `f64.add` (`0xA0`).
export const OpF64Add: u8 = 0xA0

/// `f64.sub` (`0xA1`).
export const OpF64Sub: u8 = 0xA1

/// `f64.mul` (`0xA2`).
export const OpF64Mul: u8 = 0xA2

/// `f64.div` (`0xA3`).
export const OpF64Div: u8 = 0xA3

/// `f64.min` (`0xA4`).
export const OpF64Min: u8 = 0xA4

/// `f64.max` (`0xA5`).
export const OpF64Max: u8 = 0xA5

/// `f64.copysign` (`0xA6`).
export const OpF64Copysign: u8 = 0xA6

// --- Conversions & Sign-Extension (0xA7..0xC4) ---

/// `i32.wrap_i64` (`0xA7`).
export const OpI32WrapI64: u8 = 0xA7

/// `i32.trunc_f32_s` (`0xA8`).
export const OpI32TruncF32S: u8 = 0xA8

/// `i32.trunc_f32_u` (`0xA9`).
export const OpI32TruncF32U: u8 = 0xA9

/// `i32.trunc_f64_s` (`0xAA`).
export const OpI32TruncF64S: u8 = 0xAA

/// `i32.trunc_f64_u` (`0xAB`).
export const OpI32TruncF64U: u8 = 0xAB

/// `i64.extend_i32_s` (`0xAC`).
export const OpI64ExtendI32S: u8 = 0xAC

/// `i64.extend_i32_u` (`0xAD`).
export const OpI64ExtendI32U: u8 = 0xAD

/// `i64.trunc_f32_s` (`0xAE`).
export const OpI64TruncF32S: u8 = 0xAE

/// `i64.trunc_f32_u` (`0xAF`).
export const OpI64TruncF32U: u8 = 0xAF

/// `i64.trunc_f64_s` (`0xB0`).
export const OpI64TruncF64S: u8 = 0xB0

/// `i64.trunc_f64_u` (`0xB1`).
export const OpI64TruncF64U: u8 = 0xB1

/// `f32.convert_i32_s` (`0xB2`).
export const OpF32ConvertI32S: u8 = 0xB2

/// `f32.convert_i32_u` (`0xB3`).
export const OpF32ConvertI32U: u8 = 0xB3

/// `f32.convert_i64_s` (`0xB4`).
export const OpF32ConvertI64S: u8 = 0xB4

/// `f32.convert_i64_u` (`0xB5`).
export const OpF32ConvertI64U: u8 = 0xB5

/// `f32.demote_f64` (`0xB6`).
export const OpF32DemoteF64: u8 = 0xB6

/// `f64.convert_i32_s` (`0xB7`).
export const OpF64ConvertI32S: u8 = 0xB7

/// `f64.convert_i32_u` (`0xB8`).
export const OpF64ConvertI32U: u8 = 0xB8

/// `f64.convert_i64_s` (`0xB9`).
export const OpF64ConvertI64S: u8 = 0xB9

/// `f64.convert_i64_u` (`0xBA`).
export const OpF64ConvertI64U: u8 = 0xBA

/// `f64.promote_f32` (`0xBB`).
export const OpF64PromoteF32: u8 = 0xBB

/// `i32.reinterpret_f32` (`0xBC`).
export const OpI32ReinterpretF32: u8 = 0xBC

/// `i64.reinterpret_f64` (`0xBD`).
export const OpI64ReinterpretF64: u8 = 0xBD

/// `f32.reinterpret_i32` (`0xBE`).
export const OpF32ReinterpretI32: u8 = 0xBE

/// `f64.reinterpret_i64` (`0xBF`).
export const OpF64ReinterpretI64: u8 = 0xBF

/// `i32.extend8_s` (`0xC0`).
export const OpI32Extend8S: u8 = 0xC0

/// `i32.extend16_s` (`0xC1`).
export const OpI32Extend16S: u8 = 0xC1

/// `i64.extend8_s` (`0xC2`).
export const OpI64Extend8S: u8 = 0xC2

/// `i64.extend16_s` (`0xC3`).
export const OpI64Extend16S: u8 = 0xC3

/// `i64.extend32_s` (`0xC4`).
export const OpI64Extend32S: u8 = 0xC4

// --- Reference Instructions (0xD0..0xD2) ---

/// `ref.null t` (`0xD0`).
export const OpRefNull: u8 = 0xD0

/// `ref.is_null` (`0xD1`).
export const OpRefIsNull: u8 = 0xD1

/// `ref.func x` (`0xD2`).
export const OpRefFunc: u8 = 0xD2

// --- Prefixed Instruction Bytes ---

/// Prefix byte for saturating truncation, bulk memory, and table operations (`0xFC`).
export const OpPrefixFc: u8 = 0xFC

/// Prefix byte for SIMD128 vector instructions (`0xFD`).
export const OpPrefixFd: u8 = 0xFD

// --- 0xFC Sub-Opcodes (0..17) ---

/// `i32.trunc_sat_f32_s` (`0xFC 0`).
export const FcI32TruncSatF32S: u32 = 0

/// `i32.trunc_sat_f32_u` (`0xFC 1`).
export const FcI32TruncSatF32U: u32 = 1

/// `i32.trunc_sat_f64_s` (`0xFC 2`).
export const FcI32TruncSatF64S: u32 = 2

/// `i32.trunc_sat_f64_u` (`0xFC 3`).
export const FcI32TruncSatF64U: u32 = 3

/// `i64.trunc_sat_f32_s` (`0xFC 4`).
export const FcI64TruncSatF32S: u32 = 4

/// `i64.trunc_sat_f32_u` (`0xFC 5`).
export const FcI64TruncSatF32U: u32 = 5

/// `i64.trunc_sat_f64_s` (`0xFC 6`).
export const FcI64TruncSatF64S: u32 = 6

/// `i64.trunc_sat_f64_u` (`0xFC 7`).
export const FcI64TruncSatF64U: u32 = 7

/// `memory.init` (`0xFC 8`).
export const FcMemoryInit: u32 = 8

/// `data.drop` (`0xFC 9`).
export const FcDataDrop: u32 = 9

/// `memory.copy` (`0xFC 10`).
export const FcMemoryCopy: u32 = 10

/// `memory.fill` (`0xFC 11`).
export const FcMemoryFill: u32 = 11

/// `table.init` (`0xFC 12`).
export const FcTableInit: u32 = 12

/// `elem.drop` (`0xFC 13`).
export const FcElemDrop: u32 = 13

/// `table.copy` (`0xFC 14`).
export const FcTableCopy: u32 = 14

/// `table.grow` (`0xFC 15`).
export const FcTableGrow: u32 = 15

/// `table.size` (`0xFC 16`).
export const FcTableSize: u32 = 16

/// `table.fill` (`0xFC 17`).
export const FcTableFill: u32 = 17
