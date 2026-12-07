# Programs with managed parameters

The complete result `ManagedProgramPreservation.checkedSource_rechecks`
applies to programs whose ordinary free functions and methods return by value
(including `None`) and contain only `pass` statements, with no explicit struct
initializer or destructor. Fields, parameter types, declaration order and
the numbers of declarations and arguments are unrestricted. If the typed
source entry accepts, the actual explicit program it returns passes all
three checking tiers. It may have arbitrarily many generated strict drops.
Arbitrary function, initializer and destructor bodies are not proved: the human ruled on 2026-12-07 that the general case is tested, not proved (ADR-2026-12-07-0953).
