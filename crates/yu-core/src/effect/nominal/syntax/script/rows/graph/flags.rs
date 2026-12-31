//! PortFlags.read_write and replay. A single port may have several of
//! these properties, including both a top lower bound and an annotation.
//! Keep them independent of the raw upper and lower bounds.
use super::Port;

#[derive(Clone, Copy, Default)]
pub(super) struct Flags(u16);

// Bit positions agree with PortFlags.slot. Keep the word private so
// resetting a property never drops a different observation.
macro_rules! flags {
    ($($bit:literal => $read:ident, $set:ident;)*) => {
        impl Port {
            $(
                #[inline]
                pub(super) fn $read(&self) -> bool {
                    self.flags.0 & (1 << $bit) != 0
                }

                #[inline]
                pub(super) fn $set(&mut self, value: bool) {
                    if value {
                        self.flags.0 |= 1 << $bit;
                    } else {
                        self.flags.0 &= !(1 << $bit);
                    }
                }
            )*
        }

        #[cfg(test)]
        const ACCESS: [(fn(&Port) -> bool, fn(&mut Port, bool)); 11] = [
            $((Port::$read, Port::$set),)*
        ];
    };
}

flags! {
    0 => needs_arrow, set_needs_arrow;
    // A suspended block takes its format directly at a standalone use.
    // An arrow of the same shape alone is insufficient evidence.
    1 => block_document, set_block_document;
    2 => annotated, set_annotated;
    // §4.1. A top lower bound includes functions and products. It
    // cannot be represented by a union of all scalar atoms.
    3 => top, set_top;
    // A Div output is a producer even before its dictionary is known.
    4 => dividing, set_dividing;
    5 => list_pin, set_list_pin;
    // A list pattern examines its subpatterns. A replacement supplies
    // an element. Neither reads every field of the stored element.
    6 => explicit_item_reads_only, set_explicit_item_reads_only;
    // Only the original list expression owns construction lower bounds.
    // Reopened lists can have the same container kind.
    7 => literal_center, set_literal_center;
    // Membership in covariant_joins for the many per-edge probes.
    8 => branch_join, set_branch_join;
    // A deferred product is inside this common list or option head.
    // Retain that head while comparing the nominal branch inputs.
    9 => joined_items, set_joined_items;
    // The top probe can allocate structural fields before the width
    // pass. These carry payload edges only, just like Width::align.
    10 => top_skeleton, set_top_skeleton;
}

#[test]
fn all_observations_survive_independent_updates() {
    assert_eq!(Port::default().flags.0, 0);
    for bits in 0u16..1 << ACCESS.len() {
        let mut original = Port::default();
        for (i, (_, set)) in ACCESS.iter().enumerate() {
            set(&mut original, bits & (1 << i) != 0);
        }
        assert_eq!(original.flags.0, bits);
        for (i, (get, set)) in ACCESS.iter().enumerate() {
            assert_eq!(get(&original), bits & (1 << i) != 0);
            for value in [false, true] {
                let mut fork = original;
                set(&mut fork, value);
                let expected = if value {
                    bits | (1 << i)
                } else {
                    bits & !(1 << i)
                };
                assert_eq!(fork.flags.0, expected);
                assert_eq!(get(&fork), value);
            }
        }
    }
}

#[test]
fn port_size_in_snapshots() {
    eprintln!("Port {} bytes", size_of::<Port>());
    assert!(size_of::<Port>() <= 24);
}
