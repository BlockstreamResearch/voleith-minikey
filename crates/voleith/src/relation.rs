//! What the proof system needs to know about a statement.
use voleith_gadgets::{Core, Ctx};

/// A relation: public inputs, a witness, and a circuit over them. The prover, the verifier
/// and the layout all run [`Relation::synthesize`], so they agree on the commit order.
///
/// The shape of the circuit may depend on the public inputs and the degree budget only: it is
/// counted or recorded once and cached by the type of the relation, its public inputs and the
/// budget. The prover runs it on several threads at once.
pub trait Relation: Sync {
    /// The witness the prover knows.
    type Witness: ?Sized;
    /// Domain separator, absorbed into the transcript before the parameters.
    const DOMAIN: &'static [u8];
    /// The public inputs, absorbed into the transcript after the parameters.
    fn public_inputs(&self) -> Vec<u8>;
    /// Whether the public inputs describe a supported instance. The verifier rejects others.
    fn is_valid(&self) -> bool {
        true
    }
    /// Builds the circuit. The witness is `None` when only the shape of the circuit is needed
    /// (the verifier and the layout); its inputs then take arbitrary values.
    fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, witness: Option<&Self::Witness>);
}
