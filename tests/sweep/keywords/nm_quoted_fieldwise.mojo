@fieldwise_init
struct S:
    var `if`: Int
    var b: Int


def main():
    var s = S(b=1, `if`=2)
    print(s.`if`, s.b)
