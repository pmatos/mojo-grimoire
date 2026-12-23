struct R(TrivialRegisterPassable):
    var a: Int
    def __init__(out self): self.a = 4


struct R2(TrivialRegisterPassable):
    var a: Int
    var b: Int
    def __init__(out self): self.a = 4; self.b = 5


struct S(ImplicitlyCopyable):
    var a: Int
    def __init__(out self): self.a = 4


struct S32(ImplicitlyCopyable):
    var a: Int32
    def __init__(out self): self.a = 4


def fun(x: Int) -> Int:
    return x


from std.ffi import CStringSpan, external_call


def main():
    var x = 5
    var u = UInt8(5)
    _ = external_call["labs", Pointer[Int, MutUntrackedOrigin]](Int(5))
    _ = external_call["labs", Pointer[UInt8, ImmUntrackedOrigin]](Int(5))
    _ = external_call["labs", CStringSpan[ImmUntrackedOrigin]](Int(5))
    print("ok", x, u)
