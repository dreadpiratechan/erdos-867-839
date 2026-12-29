// Lean compiler output
// Module: Erdos867839
// Imports: public import Init public import Erdos.Proofs.P0867 public import Erdos.Proofs.P0867Gen public import Erdos.Proofs.P0867Upper public import Erdos.Proofs.P0867Q144dTab public import Erdos.Proofs.P0867Q144dF1 public import Erdos.Proofs.P0867Q144dF2 public import Erdos.Proofs.P0867Q144dF3 public import Erdos.Proofs.P0867Q144d public import Erdos.Proofs.P0839 public import Erdos.Proofs.P0839Gen public import Erdos.Proofs.P0839Upper public import Erdos.Proofs.P0839Q144d
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0867(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0867Gen(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0867Upper(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0867Q144dTab(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0867Q144dF1(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0867Q144dF2(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0867Q144dF3(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0867Q144d(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0839(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0839Gen(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0839Upper(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0839Q144d(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_erdos867839_Erdos867839(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0867(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0867Gen(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0867Upper(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0867Q144dTab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0867Q144dF1(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0867Q144dF2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0867Q144dF3(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0867Q144d(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0839(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0839Gen(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0839Upper(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos867839_Erdos_Proofs_P0839Q144d(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
