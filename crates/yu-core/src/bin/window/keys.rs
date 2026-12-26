use std::collections::BTreeSet;

/// Both edges of a short tap survive until the script samples the keyboard.
#[derive(Default)]
pub(super) struct Keys {
    held: BTreeSet<String>,
    pressed: BTreeSet<String>,
    released: BTreeSet<String>,
}

impl Keys {
    pub(super) fn down(&mut self, key: &str) {
        if key.is_empty() || key.contains(char::is_whitespace) || self.held.contains(key) {
            return;
        }
        self.held.insert(key.into());
        self.pressed.insert(key.into());
    }

    pub(super) fn up(&mut self, key: &str) {
        if let Some(key) = self.held.take(key) {
            self.released.insert(key);
        }
    }

    pub(super) fn blur(&mut self) {
        self.released.append(&mut self.held);
    }

    pub(super) fn sample(&mut self) -> String {
        let names = |keys: &BTreeSet<String>| {
            keys.iter()
                .map(String::as_str)
                .collect::<Vec<_>>()
                .join(" ")
        };
        let reply = [
            names(&self.held),
            names(&self.pressed),
            names(&self.released),
        ]
        .join("\t");
        self.pressed.clear();
        self.released.clear();
        reply
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_tap_between_frames_and_a_held_key_have_independent_edges() {
        let mut keys = Keys::default();
        keys.down("right");
        keys.down("space");
        keys.up("space");
        assert_eq!(keys.sample(), "right\tright space\tspace");
        keys.down("right");
        keys.up("space");
        assert_eq!(keys.sample(), "right\t\t");
        keys.up("right");
        keys.down("right");
        assert_eq!(keys.sample(), "right\tright\tright");
    }

    #[test]
    fn losing_focus_releases_every_held_key_once() {
        let mut keys = Keys::default();
        keys.down("a");
        keys.down("a\tb");
        keys.down("b");
        keys.blur();
        assert_eq!(keys.sample(), "\ta b\ta b");
        keys.up("b");
        keys.blur();
        assert_eq!(keys.sample(), "\t\t");
    }
}
