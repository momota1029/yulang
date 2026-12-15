//! §6.1. A method may have an ordinary argument after selecting a
//! dictionary by receiver alone. Resolve its type once at declaration.
use super::*;

pub(in super::super) struct MethodArgument(Ty);

impl MethodArgument {
    pub(in super::super) fn read(types: &declarations::Scope, sig: &Node) -> Check<Self> {
        let mut parts = sig.children().peekable();
        let input = parts.next_if(Ty::argument);
        let tail = parts.next().ok_or_else(|| unsupported(sig))?;
        if parts.next().is_some()
            || tail.kind() != K::TypeArrowTail
            || !tokens(&tail).map(|t| t.kind()).eq([K::Arrow])
        {
            return Err(unsupported(sig));
        }
        let ty = Ty::read(types, sig, input)?;
        match ty {
            Ty::Scalar(_) | Ty::List(_) | Ty::Unit => Ok(Self(ty)),
            _ => Err(unsupported(sig)),
        }
    }

    pub(in super::super) fn payload(&self) -> rows::Payload {
        self.0.payload().expect("closed method input")
    }

    pub(in super::super) fn bind(
        &self,
        d: &mut Driver<'_>,
        _origin: &Env,
        value: Data,
        site: &Node,
    ) -> Check<Data> {
        Ok(d.typed_port(value, self.0, site)?.data(Some(self.0)))
    }
}
