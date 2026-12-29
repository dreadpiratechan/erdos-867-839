// Lean compiler output
// Module: Erdos.Proofs.P0867Q144d
// Imports: public import Init public import Erdos.Proofs.P0867Q144dF1 public import Erdos.Proofs.P0867Q144dF2 public import Erdos.Proofs.P0867Q144dF3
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
lean_object* initialize_erdos867839_Erdos_Proofs_P0867Q144dF1(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0867Q144dF2(uint8_t builtin);
lean_object* initialize_erdos867839_Erdos_Proofs_P0867Q144dF3(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_erdos867839_Erdos_Proofs_P0867Q144d(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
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
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
