use rustc_middle::ty::TyCtxt;
use std::cell::Cell;
use std::rc::Rc;

/// Active THIR destinations, innermost first. Only a target of a valued
/// or non-local jump needs an explicit handler in the generated program.
pub(crate) struct JumpTarget {
    pub(crate) id: rustc_hir::ItemLocalId,
    pub(crate) is_loop: bool,
    pub(crate) used: Cell<bool>,
    pub(crate) parent: Option<Rc<JumpTarget>>,
}

/// The environment used for the translation steps, holding various state
/// information
pub(crate) struct Env<'a> {
    pub(crate) tcx: TyCtxt<'a>,
    pub(crate) axiomatize: bool,
    pub(crate) target: Option<Rc<JumpTarget>>,
}

/// emits a warning with the given messages
pub(crate) fn emit_warning_with_note(
    env: &Env,
    span: &rustc_span::Span,
    warning_msg: &str,
    note_msg: Option<&str>,
) {
    let mut warn = env
        .tcx
        .sess
        .dcx()
        .struct_span_warn(*span, warning_msg.to_string());

    if let Some(note) = note_msg {
        warn.note(note.to_string());
    }

    warn.emit();
}
