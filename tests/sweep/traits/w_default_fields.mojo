@fieldwise_init
struct In(Writable):
    var n: Int


@fieldwise_init
struct S(Writable):
    var a: Int
    var b: Bool
    var s: String
    var i: In


def main():
    print(S(1, True, "x", In(2)))
