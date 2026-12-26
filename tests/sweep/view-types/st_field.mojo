struct S(TrivialRegisterPassable):
    var s: StaticString

    def __init__(out self):
        self.s = "a"


struct R(RegisterPassable):
    var s: StringSpan[ImmStaticOrigin]

    def __init__(out self):
        self.s = "b"


def main() raises:
    var s = S()
    var t = s
    var r = R()
    print(s.s, t.s, r.s)
