# Borrowed arguments at a call

For a free call or a method on directly named whole variables, pre-call
destruction protects each borrowed argument, including a variable that
also appears by value. With a distinct owned-slot order, readable
dying owned inputs and readable non-alias bindings for the retained
arguments, the actual lowered call checks at the original result type
and consumes precisely its scheduled roots. Method selection uses the
same receiver type before and after the releases
(`CallLive.checked_call`, `CallLive.checked_method`, #38). These
results cover calls without an in-place replacement target.
