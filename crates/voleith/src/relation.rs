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
    /// Whether the committed bits from the middle of the circuit may serve as the free-XOR labels of the
    /// CRT masks, as FAEST v3 uses the first 128 bits of its AES key, instead of 128 dedicated random rows.
    /// This saves `128 (tau - 1)` bits of proof. The labels then are the VOLE's random bits on the 128 witness
    /// rows from the 128-row chunk nearest the middle, which the proof reveals XOR the committed bits: a verifier who
    /// guesses those 128 committed bits learns the masks and so a hash of the witness. Say `true` only if
    /// they are as hard to guess as the witness itself (up to 128 bits), such as mid-round values of a
    /// hash of the whole witness; a verifier who can guess the witness can check the guess on the statement anyway.
    /// A method rather than a constant, so that a statement that names one of several relations can follow it.
    fn witness_labels(&self) -> bool {
        false
    }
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
