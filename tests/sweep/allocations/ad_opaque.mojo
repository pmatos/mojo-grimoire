from std.memory import OpaquePointer


def main():
    var x = 5
    var p: OpaquePointer[MutUntrackedOrigin] = Pointer[NoneType, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=x)))
    print(Int(p) == Int(Pointer(to=x)))
