// WebAssembly Core 2.0 SIMD128 (`0xFD`) sub-opcode constants (all 236 valid opcodes in 0..255, Section 5.4.7).

/// `v128.load` (`0xFD 0`).
export const SimdV128Load: u32 = 0

/// `v128.load8x8_s` (`0xFD 1`).
export const SimdV128Load8x8S: u32 = 1

/// `v128.load8x8_u` (`0xFD 2`).
export const SimdV128Load8x8U: u32 = 2

/// `v128.load16x4_s` (`0xFD 3`).
export const SimdV128Load16x4S: u32 = 3

/// `v128.load16x4_u` (`0xFD 4`).
export const SimdV128Load16x4U: u32 = 4

/// `v128.load32x2_s` (`0xFD 5`).
export const SimdV128Load32x2S: u32 = 5

/// `v128.load32x2_u` (`0xFD 6`).
export const SimdV128Load32x2U: u32 = 6

/// `v128.load8_splat` (`0xFD 7`).
export const SimdV128Load8Splat: u32 = 7

/// `v128.load16_splat` (`0xFD 8`).
export const SimdV128Load16Splat: u32 = 8

/// `v128.load32_splat` (`0xFD 9`).
export const SimdV128Load32Splat: u32 = 9

/// `v128.load64_splat` (`0xFD 10`).
export const SimdV128Load64Splat: u32 = 10

/// `v128.store` (`0xFD 11`).
export const SimdV128Store: u32 = 11

/// `v128.const` (`0xFD 12`).
export const SimdV128Const: u32 = 12

/// `i8x16.shuffle` (`0xFD 13`).
export const SimdI8x16Shuffle: u32 = 13

/// `i8x16.swizzle` (`0xFD 14`).
export const SimdI8x16Swizzle: u32 = 14

/// `i8x16.splat` (`0xFD 15`).
export const SimdI8x16Splat: u32 = 15

/// `i16x8.splat` (`0xFD 16`).
export const SimdI16x8Splat: u32 = 16

/// `i32x4.splat` (`0xFD 17`).
export const SimdI32x4Splat: u32 = 17

/// `i64x2.splat` (`0xFD 18`).
export const SimdI64x2Splat: u32 = 18

/// `f32x4.splat` (`0xFD 19`).
export const SimdF32x4Splat: u32 = 19

/// `f64x2.splat` (`0xFD 20`).
export const SimdF64x2Splat: u32 = 20

/// `i8x16.extract_lane_s` (`0xFD 21`).
export const SimdI8x16ExtractLaneS: u32 = 21

/// `i8x16.extract_lane_u` (`0xFD 22`).
export const SimdI8x16ExtractLaneU: u32 = 22

/// `i8x16.replace_lane` (`0xFD 23`).
export const SimdI8x16ReplaceLane: u32 = 23

/// `i16x8.extract_lane_s` (`0xFD 24`).
export const SimdI16x8ExtractLaneS: u32 = 24

/// `i16x8.extract_lane_u` (`0xFD 25`).
export const SimdI16x8ExtractLaneU: u32 = 25

/// `i16x8.replace_lane` (`0xFD 26`).
export const SimdI16x8ReplaceLane: u32 = 26

/// `i32x4.extract_lane` (`0xFD 27`).
export const SimdI32x4ExtractLane: u32 = 27

/// `i32x4.replace_lane` (`0xFD 28`).
export const SimdI32x4ReplaceLane: u32 = 28

/// `i64x2.extract_lane` (`0xFD 29`).
export const SimdI64x2ExtractLane: u32 = 29

/// `i64x2.replace_lane` (`0xFD 30`).
export const SimdI64x2ReplaceLane: u32 = 30

/// `f32x4.extract_lane` (`0xFD 31`).
export const SimdF32x4ExtractLane: u32 = 31

/// `f32x4.replace_lane` (`0xFD 32`).
export const SimdF32x4ReplaceLane: u32 = 32

/// `f64x2.extract_lane` (`0xFD 33`).
export const SimdF64x2ExtractLane: u32 = 33

/// `f64x2.replace_lane` (`0xFD 34`).
export const SimdF64x2ReplaceLane: u32 = 34

/// `i8x16.eq` (`0xFD 35`).
export const SimdI8x16Eq: u32 = 35

/// `i8x16.ne` (`0xFD 36`).
export const SimdI8x16Ne: u32 = 36

/// `i8x16.lt_s` (`0xFD 37`).
export const SimdI8x16LtS: u32 = 37

/// `i8x16.lt_u` (`0xFD 38`).
export const SimdI8x16LtU: u32 = 38

/// `i8x16.gt_s` (`0xFD 39`).
export const SimdI8x16GtS: u32 = 39

/// `i8x16.gt_u` (`0xFD 40`).
export const SimdI8x16GtU: u32 = 40

/// `i8x16.le_s` (`0xFD 41`).
export const SimdI8x16LeS: u32 = 41

/// `i8x16.le_u` (`0xFD 42`).
export const SimdI8x16LeU: u32 = 42

/// `i8x16.ge_s` (`0xFD 43`).
export const SimdI8x16GeS: u32 = 43

/// `i8x16.ge_u` (`0xFD 44`).
export const SimdI8x16GeU: u32 = 44

/// `i16x8.eq` (`0xFD 45`).
export const SimdI16x8Eq: u32 = 45

/// `i16x8.ne` (`0xFD 46`).
export const SimdI16x8Ne: u32 = 46

/// `i16x8.lt_s` (`0xFD 47`).
export const SimdI16x8LtS: u32 = 47

/// `i16x8.lt_u` (`0xFD 48`).
export const SimdI16x8LtU: u32 = 48

/// `i16x8.gt_s` (`0xFD 49`).
export const SimdI16x8GtS: u32 = 49

/// `i16x8.gt_u` (`0xFD 50`).
export const SimdI16x8GtU: u32 = 50

/// `i16x8.le_s` (`0xFD 51`).
export const SimdI16x8LeS: u32 = 51

/// `i16x8.le_u` (`0xFD 52`).
export const SimdI16x8LeU: u32 = 52

/// `i16x8.ge_s` (`0xFD 53`).
export const SimdI16x8GeS: u32 = 53

/// `i16x8.ge_u` (`0xFD 54`).
export const SimdI16x8GeU: u32 = 54

/// `i32x4.eq` (`0xFD 55`).
export const SimdI32x4Eq: u32 = 55

/// `i32x4.ne` (`0xFD 56`).
export const SimdI32x4Ne: u32 = 56

/// `i32x4.lt_s` (`0xFD 57`).
export const SimdI32x4LtS: u32 = 57

/// `i32x4.lt_u` (`0xFD 58`).
export const SimdI32x4LtU: u32 = 58

/// `i32x4.gt_s` (`0xFD 59`).
export const SimdI32x4GtS: u32 = 59

/// `i32x4.gt_u` (`0xFD 60`).
export const SimdI32x4GtU: u32 = 60

/// `i32x4.le_s` (`0xFD 61`).
export const SimdI32x4LeS: u32 = 61

/// `i32x4.le_u` (`0xFD 62`).
export const SimdI32x4LeU: u32 = 62

/// `i32x4.ge_s` (`0xFD 63`).
export const SimdI32x4GeS: u32 = 63

/// `i32x4.ge_u` (`0xFD 64`).
export const SimdI32x4GeU: u32 = 64

/// `f32x4.eq` (`0xFD 65`).
export const SimdF32x4Eq: u32 = 65

/// `f32x4.ne` (`0xFD 66`).
export const SimdF32x4Ne: u32 = 66

/// `f32x4.lt` (`0xFD 67`).
export const SimdF32x4Lt: u32 = 67

/// `f32x4.gt` (`0xFD 68`).
export const SimdF32x4Gt: u32 = 68

/// `f32x4.le` (`0xFD 69`).
export const SimdF32x4Le: u32 = 69

/// `f32x4.ge` (`0xFD 70`).
export const SimdF32x4Ge: u32 = 70

/// `f64x2.eq` (`0xFD 71`).
export const SimdF64x2Eq: u32 = 71

/// `f64x2.ne` (`0xFD 72`).
export const SimdF64x2Ne: u32 = 72

/// `f64x2.lt` (`0xFD 73`).
export const SimdF64x2Lt: u32 = 73

/// `f64x2.gt` (`0xFD 74`).
export const SimdF64x2Gt: u32 = 74

/// `f64x2.le` (`0xFD 75`).
export const SimdF64x2Le: u32 = 75

/// `f64x2.ge` (`0xFD 76`).
export const SimdF64x2Ge: u32 = 76

/// `v128.not` (`0xFD 77`).
export const SimdV128Not: u32 = 77

/// `v128.and` (`0xFD 78`).
export const SimdV128And: u32 = 78

/// `v128.andnot` (`0xFD 79`).
export const SimdV128Andnot: u32 = 79

/// `v128.or` (`0xFD 80`).
export const SimdV128Or: u32 = 80

/// `v128.xor` (`0xFD 81`).
export const SimdV128Xor: u32 = 81

/// `v128.bitselect` (`0xFD 82`).
export const SimdV128Bitselect: u32 = 82

/// `v128.any_true` (`0xFD 83`).
export const SimdV128AnyTrue: u32 = 83

/// `v128.load8_lane` (`0xFD 84`).
export const SimdV128Load8Lane: u32 = 84

/// `v128.load16_lane` (`0xFD 85`).
export const SimdV128Load16Lane: u32 = 85

/// `v128.load32_lane` (`0xFD 86`).
export const SimdV128Load32Lane: u32 = 86

/// `v128.load64_lane` (`0xFD 87`).
export const SimdV128Load64Lane: u32 = 87

/// `v128.store8_lane` (`0xFD 88`).
export const SimdV128Store8Lane: u32 = 88

/// `v128.store16_lane` (`0xFD 89`).
export const SimdV128Store16Lane: u32 = 89

/// `v128.store32_lane` (`0xFD 90`).
export const SimdV128Store32Lane: u32 = 90

/// `v128.store64_lane` (`0xFD 91`).
export const SimdV128Store64Lane: u32 = 91

/// `v128.load32_zero` (`0xFD 92`).
export const SimdV128Load32Zero: u32 = 92

/// `v128.load64_zero` (`0xFD 93`).
export const SimdV128Load64Zero: u32 = 93

/// `f32x4.demote_f64x2_zero` (`0xFD 94`).
export const SimdF32x4DemoteF64x2Zero: u32 = 94

/// `f64x2.promote_low_f32x4` (`0xFD 95`).
export const SimdF64x2PromoteLowF32x4: u32 = 95

/// `i8x16.abs` (`0xFD 96`).
export const SimdI8x16Abs: u32 = 96

/// `i8x16.neg` (`0xFD 97`).
export const SimdI8x16Neg: u32 = 97

/// `i8x16.popcnt` (`0xFD 98`).
export const SimdI8x16Popcnt: u32 = 98

/// `i8x16.all_true` (`0xFD 99`).
export const SimdI8x16AllTrue: u32 = 99

/// `i8x16.bitmask` (`0xFD 100`).
export const SimdI8x16Bitmask: u32 = 100

/// `i8x16.narrow_i16x8_s` (`0xFD 101`).
export const SimdI8x16NarrowI16x8S: u32 = 101

/// `i8x16.narrow_i16x8_u` (`0xFD 102`).
export const SimdI8x16NarrowI16x8U: u32 = 102

/// `f32x4.ceil` (`0xFD 103`).
export const SimdF32x4Ceil: u32 = 103

/// `f32x4.floor` (`0xFD 104`).
export const SimdF32x4Floor: u32 = 104

/// `f32x4.trunc` (`0xFD 105`).
export const SimdF32x4Trunc: u32 = 105

/// `f32x4.nearest` (`0xFD 106`).
export const SimdF32x4Nearest: u32 = 106

/// `i8x16.shl` (`0xFD 107`).
export const SimdI8x16Shl: u32 = 107

/// `i8x16.shr_s` (`0xFD 108`).
export const SimdI8x16ShrS: u32 = 108

/// `i8x16.shr_u` (`0xFD 109`).
export const SimdI8x16ShrU: u32 = 109

/// `i8x16.add` (`0xFD 110`).
export const SimdI8x16Add: u32 = 110

/// `i8x16.add_sat_s` (`0xFD 111`).
export const SimdI8x16AddSatS: u32 = 111

/// `i8x16.add_sat_u` (`0xFD 112`).
export const SimdI8x16AddSatU: u32 = 112

/// `i8x16.sub` (`0xFD 113`).
export const SimdI8x16Sub: u32 = 113

/// `i8x16.sub_sat_s` (`0xFD 114`).
export const SimdI8x16SubSatS: u32 = 114

/// `i8x16.sub_sat_u` (`0xFD 115`).
export const SimdI8x16SubSatU: u32 = 115

/// `f64x2.ceil` (`0xFD 116`).
export const SimdF64x2Ceil: u32 = 116

/// `f64x2.floor` (`0xFD 117`).
export const SimdF64x2Floor: u32 = 117

/// `i8x16.min_s` (`0xFD 118`).
export const SimdI8x16MinS: u32 = 118

/// `i8x16.min_u` (`0xFD 119`).
export const SimdI8x16MinU: u32 = 119

/// `i8x16.max_s` (`0xFD 120`).
export const SimdI8x16MaxS: u32 = 120

/// `i8x16.max_u` (`0xFD 121`).
export const SimdI8x16MaxU: u32 = 121

/// `f64x2.trunc` (`0xFD 122`).
export const SimdF64x2Trunc: u32 = 122

/// `i8x16.avgr_u` (`0xFD 123`).
export const SimdI8x16AvgrU: u32 = 123

/// `i16x8.extadd_pairwise_i8x16_s` (`0xFD 124`).
export const SimdI16x8ExtaddPairwiseI8x16S: u32 = 124

/// `i16x8.extadd_pairwise_i8x16_u` (`0xFD 125`).
export const SimdI16x8ExtaddPairwiseI8x16U: u32 = 125

/// `i32x4.extadd_pairwise_i16x8_s` (`0xFD 126`).
export const SimdI32x4ExtaddPairwiseI16x8S: u32 = 126

/// `i32x4.extadd_pairwise_i16x8_u` (`0xFD 127`).
export const SimdI32x4ExtaddPairwiseI16x8U: u32 = 127

/// `i16x8.abs` (`0xFD 128`).
export const SimdI16x8Abs: u32 = 128

/// `i16x8.neg` (`0xFD 129`).
export const SimdI16x8Neg: u32 = 129

/// `i16x8.q15mulr_sat_s` (`0xFD 130`).
export const SimdI16x8Q15mulrSatS: u32 = 130

/// `i16x8.all_true` (`0xFD 131`).
export const SimdI16x8AllTrue: u32 = 131

/// `i16x8.bitmask` (`0xFD 132`).
export const SimdI16x8Bitmask: u32 = 132

/// `i16x8.narrow_i32x4_s` (`0xFD 133`).
export const SimdI16x8NarrowI32x4S: u32 = 133

/// `i16x8.narrow_i32x4_u` (`0xFD 134`).
export const SimdI16x8NarrowI32x4U: u32 = 134

/// `i16x8.extend_low_i8x16_s` (`0xFD 135`).
export const SimdI16x8ExtendLowI8x16S: u32 = 135

/// `i16x8.extend_high_i8x16_s` (`0xFD 136`).
export const SimdI16x8ExtendHighI8x16S: u32 = 136

/// `i16x8.extend_low_i8x16_u` (`0xFD 137`).
export const SimdI16x8ExtendLowI8x16U: u32 = 137

/// `i16x8.extend_high_i8x16_u` (`0xFD 138`).
export const SimdI16x8ExtendHighI8x16U: u32 = 138

/// `i16x8.shl` (`0xFD 139`).
export const SimdI16x8Shl: u32 = 139

/// `i16x8.shr_s` (`0xFD 140`).
export const SimdI16x8ShrS: u32 = 140

/// `i16x8.shr_u` (`0xFD 141`).
export const SimdI16x8ShrU: u32 = 141

/// `i16x8.add` (`0xFD 142`).
export const SimdI16x8Add: u32 = 142

/// `i16x8.add_sat_s` (`0xFD 143`).
export const SimdI16x8AddSatS: u32 = 143

/// `i16x8.add_sat_u` (`0xFD 144`).
export const SimdI16x8AddSatU: u32 = 144

/// `i16x8.sub` (`0xFD 145`).
export const SimdI16x8Sub: u32 = 145

/// `i16x8.sub_sat_s` (`0xFD 146`).
export const SimdI16x8SubSatS: u32 = 146

/// `i16x8.sub_sat_u` (`0xFD 147`).
export const SimdI16x8SubSatU: u32 = 147

/// `f64x2.nearest` (`0xFD 148`).
export const SimdF64x2Nearest: u32 = 148

/// `i16x8.mul` (`0xFD 149`).
export const SimdI16x8Mul: u32 = 149

/// `i16x8.min_s` (`0xFD 150`).
export const SimdI16x8MinS: u32 = 150

/// `i16x8.min_u` (`0xFD 151`).
export const SimdI16x8MinU: u32 = 151

/// `i16x8.max_s` (`0xFD 152`).
export const SimdI16x8MaxS: u32 = 152

/// `i16x8.max_u` (`0xFD 153`).
export const SimdI16x8MaxU: u32 = 153

/// `i16x8.avgr_u` (`0xFD 155`).
export const SimdI16x8AvgrU: u32 = 155

/// `i16x8.extmul_low_i8x16_s` (`0xFD 156`).
export const SimdI16x8ExtmulLowI8x16S: u32 = 156

/// `i16x8.extmul_high_i8x16_s` (`0xFD 157`).
export const SimdI16x8ExtmulHighI8x16S: u32 = 157

/// `i16x8.extmul_low_i8x16_u` (`0xFD 158`).
export const SimdI16x8ExtmulLowI8x16U: u32 = 158

/// `i16x8.extmul_high_i8x16_u` (`0xFD 159`).
export const SimdI16x8ExtmulHighI8x16U: u32 = 159

/// `i32x4.abs` (`0xFD 160`).
export const SimdI32x4Abs: u32 = 160

/// `i32x4.neg` (`0xFD 161`).
export const SimdI32x4Neg: u32 = 161

/// `i32x4.all_true` (`0xFD 163`).
export const SimdI32x4AllTrue: u32 = 163

/// `i32x4.bitmask` (`0xFD 164`).
export const SimdI32x4Bitmask: u32 = 164

/// `i32x4.extend_low_i16x8_s` (`0xFD 167`).
export const SimdI32x4ExtendLowI16x8S: u32 = 167

/// `i32x4.extend_high_i16x8_s` (`0xFD 168`).
export const SimdI32x4ExtendHighI16x8S: u32 = 168

/// `i32x4.extend_low_i16x8_u` (`0xFD 169`).
export const SimdI32x4ExtendLowI16x8U: u32 = 169

/// `i32x4.extend_high_i16x8_u` (`0xFD 170`).
export const SimdI32x4ExtendHighI16x8U: u32 = 170

/// `i32x4.shl` (`0xFD 171`).
export const SimdI32x4Shl: u32 = 171

/// `i32x4.shr_s` (`0xFD 172`).
export const SimdI32x4ShrS: u32 = 172

/// `i32x4.shr_u` (`0xFD 173`).
export const SimdI32x4ShrU: u32 = 173

/// `i32x4.add` (`0xFD 174`).
export const SimdI32x4Add: u32 = 174

/// `i32x4.sub` (`0xFD 177`).
export const SimdI32x4Sub: u32 = 177

/// `i32x4.mul` (`0xFD 181`).
export const SimdI32x4Mul: u32 = 181

/// `i32x4.min_s` (`0xFD 182`).
export const SimdI32x4MinS: u32 = 182

/// `i32x4.min_u` (`0xFD 183`).
export const SimdI32x4MinU: u32 = 183

/// `i32x4.max_s` (`0xFD 184`).
export const SimdI32x4MaxS: u32 = 184

/// `i32x4.max_u` (`0xFD 185`).
export const SimdI32x4MaxU: u32 = 185

/// `i32x4.dot_i16x8_s` (`0xFD 186`).
export const SimdI32x4DotI16x8S: u32 = 186

/// `i32x4.extmul_low_i16x8_s` (`0xFD 188`).
export const SimdI32x4ExtmulLowI16x8S: u32 = 188

/// `i32x4.extmul_high_i16x8_s` (`0xFD 189`).
export const SimdI32x4ExtmulHighI16x8S: u32 = 189

/// `i32x4.extmul_low_i16x8_u` (`0xFD 190`).
export const SimdI32x4ExtmulLowI16x8U: u32 = 190

/// `i32x4.extmul_high_i16x8_u` (`0xFD 191`).
export const SimdI32x4ExtmulHighI16x8U: u32 = 191

/// `i64x2.abs` (`0xFD 192`).
export const SimdI64x2Abs: u32 = 192

/// `i64x2.neg` (`0xFD 193`).
export const SimdI64x2Neg: u32 = 193

/// `i64x2.all_true` (`0xFD 195`).
export const SimdI64x2AllTrue: u32 = 195

/// `i64x2.bitmask` (`0xFD 196`).
export const SimdI64x2Bitmask: u32 = 196

/// `i64x2.extend_low_i32x4_s` (`0xFD 199`).
export const SimdI64x2ExtendLowI32x4S: u32 = 199

/// `i64x2.extend_high_i32x4_s` (`0xFD 200`).
export const SimdI64x2ExtendHighI32x4S: u32 = 200

/// `i64x2.extend_low_i32x4_u` (`0xFD 201`).
export const SimdI64x2ExtendLowI32x4U: u32 = 201

/// `i64x2.extend_high_i32x4_u` (`0xFD 202`).
export const SimdI64x2ExtendHighI32x4U: u32 = 202

/// `i64x2.shl` (`0xFD 203`).
export const SimdI64x2Shl: u32 = 203

/// `i64x2.shr_s` (`0xFD 204`).
export const SimdI64x2ShrS: u32 = 204

/// `i64x2.shr_u` (`0xFD 205`).
export const SimdI64x2ShrU: u32 = 205

/// `i64x2.add` (`0xFD 206`).
export const SimdI64x2Add: u32 = 206

/// `i64x2.sub` (`0xFD 209`).
export const SimdI64x2Sub: u32 = 209

/// `i64x2.mul` (`0xFD 213`).
export const SimdI64x2Mul: u32 = 213

/// `i64x2.eq` (`0xFD 214`).
export const SimdI64x2Eq: u32 = 214

/// `i64x2.ne` (`0xFD 215`).
export const SimdI64x2Ne: u32 = 215

/// `i64x2.lt_s` (`0xFD 216`).
export const SimdI64x2LtS: u32 = 216

/// `i64x2.gt_s` (`0xFD 217`).
export const SimdI64x2GtS: u32 = 217

/// `i64x2.le_s` (`0xFD 218`).
export const SimdI64x2LeS: u32 = 218

/// `i64x2.ge_s` (`0xFD 219`).
export const SimdI64x2GeS: u32 = 219

/// `i64x2.extmul_low_i32x4_s` (`0xFD 220`).
export const SimdI64x2ExtmulLowI32x4S: u32 = 220

/// `i64x2.extmul_high_i32x4_s` (`0xFD 221`).
export const SimdI64x2ExtmulHighI32x4S: u32 = 221

/// `i64x2.extmul_low_i32x4_u` (`0xFD 222`).
export const SimdI64x2ExtmulLowI32x4U: u32 = 222

/// `i64x2.extmul_high_i32x4_u` (`0xFD 223`).
export const SimdI64x2ExtmulHighI32x4U: u32 = 223

/// `f32x4.abs` (`0xFD 224`).
export const SimdF32x4Abs: u32 = 224

/// `f32x4.neg` (`0xFD 225`).
export const SimdF32x4Neg: u32 = 225

/// `f32x4.sqrt` (`0xFD 227`).
export const SimdF32x4Sqrt: u32 = 227

/// `f32x4.add` (`0xFD 228`).
export const SimdF32x4Add: u32 = 228

/// `f32x4.sub` (`0xFD 229`).
export const SimdF32x4Sub: u32 = 229

/// `f32x4.mul` (`0xFD 230`).
export const SimdF32x4Mul: u32 = 230

/// `f32x4.div` (`0xFD 231`).
export const SimdF32x4Div: u32 = 231

/// `f32x4.min` (`0xFD 232`).
export const SimdF32x4Min: u32 = 232

/// `f32x4.max` (`0xFD 233`).
export const SimdF32x4Max: u32 = 233

/// `f32x4.pmin` (`0xFD 234`).
export const SimdF32x4Pmin: u32 = 234

/// `f32x4.pmax` (`0xFD 235`).
export const SimdF32x4Pmax: u32 = 235

/// `f64x2.abs` (`0xFD 236`).
export const SimdF64x2Abs: u32 = 236

/// `f64x2.neg` (`0xFD 237`).
export const SimdF64x2Neg: u32 = 237

/// `f64x2.sqrt` (`0xFD 239`).
export const SimdF64x2Sqrt: u32 = 239

/// `f64x2.add` (`0xFD 240`).
export const SimdF64x2Add: u32 = 240

/// `f64x2.sub` (`0xFD 241`).
export const SimdF64x2Sub: u32 = 241

/// `f64x2.mul` (`0xFD 242`).
export const SimdF64x2Mul: u32 = 242

/// `f64x2.div` (`0xFD 243`).
export const SimdF64x2Div: u32 = 243

/// `f64x2.min` (`0xFD 244`).
export const SimdF64x2Min: u32 = 244

/// `f64x2.max` (`0xFD 245`).
export const SimdF64x2Max: u32 = 245

/// `f64x2.pmin` (`0xFD 246`).
export const SimdF64x2Pmin: u32 = 246

/// `f64x2.pmax` (`0xFD 247`).
export const SimdF64x2Pmax: u32 = 247

/// `i32x4.trunc_sat_f32x4_s` (`0xFD 248`).
export const SimdI32x4TruncSatF32x4S: u32 = 248

/// `i32x4.trunc_sat_f32x4_u` (`0xFD 249`).
export const SimdI32x4TruncSatF32x4U: u32 = 249

/// `f32x4.convert_i32x4_s` (`0xFD 250`).
export const SimdF32x4ConvertI32x4S: u32 = 250

/// `f32x4.convert_i32x4_u` (`0xFD 251`).
export const SimdF32x4ConvertI32x4U: u32 = 251

/// `i32x4.trunc_sat_f64x2_s_zero` (`0xFD 252`).
export const SimdI32x4TruncSatF64x2SZero: u32 = 252

/// `i32x4.trunc_sat_f64x2_u_zero` (`0xFD 253`).
export const SimdI32x4TruncSatF64x2UZero: u32 = 253

/// `f64x2.convert_low_i32x4_s` (`0xFD 254`).
export const SimdF64x2ConvertLowI32x4S: u32 = 254

/// `f64x2.convert_low_i32x4_u` (`0xFD 255`).
export const SimdF64x2ConvertLowI32x4U: u32 = 255
