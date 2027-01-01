//! Binary iteration of a transition on private working state. An action
//! may decline at any step. The caller retains the original arguments.
pub(in super::super) trait Action {
    type State;

    fn apply(&mut self, x: &mut Self::State) -> Option<()>;

    /// The new transition must act like two consecutive applications
    /// of the old one, in that order. See Repeated.fold in Rig.lean.
    fn square(&mut self) -> Option<()>;

    /// A skipped bit cannot change the state. Wide integers may need
    /// to check the size of its image before the next square.
    fn skip(&mut self, _: &Self::State) -> Option<()> {
        Some(())
    }

    #[inline]
    fn repeat(&mut self, x: &mut Self::State, mut count: usize) -> Option<()> {
        while count != 0 {
            if count & 1 != 0 {
                self.apply(x)?;
            } else {
                self.skip(x)?;
            }
            count >>= 1;
            if count != 0 {
                self.square()?;
            }
        }
        Some(())
    }
}
