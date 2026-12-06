// Why: internal object methods exchange property attributes and accessors without
// heap-allocating intermediate descriptor objects.
// What: DescValue..DescConfigurable flags, PropertyDescriptor, DataDescriptor,
// AccessorDescriptor, ValueOnly, IsAccessorDescriptor, IsDataDescriptor,
// IsGenericDescriptor, and Described.
// How: packs field-presence bits and shape attribute flags into two u8 fields alongside
// value, getter, and setter words in a five-word value struct.

import oct_heap.word
import oct_object.elements
import oct_object.prop
import oct_object.shape

/// Field bit: [[Value]] is present.
export const DescValue: u8 = 1 << 0
/// Field bit: [[Get]] is present.
export const DescGet: u8 = 1 << 1
/// Field bit: [[Set]] is present.
export const DescSet: u8 = 1 << 2
/// Field bit: [[Writable]] is present (its value is `shape.AttrWritable` in `attrs`).
export const DescWritable: u8 = 1 << 3
/// Field bit: [[Enumerable]] is present (`shape.AttrEnumerable`).
export const DescEnumerable: u8 = 1 << 4
/// Field bit: [[Configurable]] is present (`shape.AttrConfigurable`).
export const DescConfigurable: u8 = 1 << 5

/// The three boolean attributes a descriptor can carry.
const BoolAttrs: u8 = shape.AttrWritable | shape.AttrEnumerable | shape.AttrConfigurable

/// A Property Descriptor (ECMA-262 6.2.6): `present` names the present fields; `attrs` holds the present boolean fields'
/// values as shape attribute bits; `value`, `get` and `set` hold the present value fields (`undefined` otherwise).
export struct PropertyDescriptor {
    export present: u8
    export attrs: u8
    export value: word.Value
    export get: word.Value
    export set: word.Value
}

/// A fully populated data descriptor with `value` and the boolean attributes of `attrs`.
export DataDescriptor(value: word.Value, attrs: u8): PropertyDescriptor {
    return PropertyDescriptor(
        present: DescValue | DescWritable | DescEnumerable | DescConfigurable,
        attrs: attrs & BoolAttrs,
        value: value,
        get: word.Undefined,
        set: word.Undefined,
    )
}

/// A fully populated accessor descriptor with `get`, `set` and the enumerable and configurable bits of `attrs`.
export AccessorDescriptor(get: word.Value, set: word.Value, attrs: u8): PropertyDescriptor {
    return PropertyDescriptor(
        present: DescGet | DescSet | DescEnumerable | DescConfigurable,
        attrs: attrs & (shape.AttrEnumerable | shape.AttrConfigurable),
        value: word.Undefined,
        get: get,
        set: set,
    )
}

/// The descriptor `{ [[Value]]: value }` that OrdinarySetWithOwnDescriptor defines on an existing property (step 2.d.iii).
export ValueOnly(value: word.Value): PropertyDescriptor {
    return PropertyDescriptor(present: DescValue, attrs: 0, value: value, get: word.Undefined, set: word.Undefined)
}

/// True when the descriptor has field `bit`.
export PropertyDescriptor.Has(&self, bit: u8): bool {
    return (self.present & bit) != 0
}

// ECMA-262 6.2.6.1 IsAccessorDescriptor (sec-isaccessordescriptor)
/// True when `d` has [[Get]] or [[Set]].
export IsAccessorDescriptor(d: &PropertyDescriptor): bool {
    // 1. If Desc has a [[Get]] field, return true. 2. If Desc has a [[Set]] field, return true. 3. Return false.
    return (d.present & (DescGet | DescSet)) != 0
}

// ECMA-262 6.2.6.2 IsDataDescriptor (sec-isdatadescriptor)
/// True when `d` has [[Value]] or [[Writable]].
export IsDataDescriptor(d: &PropertyDescriptor): bool {
    // 1. If Desc has a [[Value]] field, return true. 2. If Desc has a [[Writable]] field, return true. 3. Return false.
    return (d.present & (DescValue | DescWritable)) != 0
}

// ECMA-262 6.2.6.3 IsGenericDescriptor (sec-isgenericdescriptor)
/// True when `d` is neither an accessor nor a data descriptor.
export IsGenericDescriptor(d: &PropertyDescriptor): bool {
    // 1. If IsAccessorDescriptor(Desc) is true, return false. 2. If IsDataDescriptor(Desc) is true, return false.
    // 3. Return true.
    return !IsAccessorDescriptor(d) && !IsDataDescriptor(d)
}

/// The fully populated descriptor of a stored property (S13, PR2): a data property's value and attributes, or an
/// accessor's getter and setter read from the pair its slot holds.
export Described(h: &elements.ObjectHeap, p: elements.Property): PropertyDescriptor {
    if (p.attrs & shape.AttrAccessor) != 0 {
        return AccessorDescriptor(prop.PairGetter(h, p.value), prop.PairSetter(h, p.value), p.attrs)
    }
    return DataDescriptor(p.value, p.attrs)
}
