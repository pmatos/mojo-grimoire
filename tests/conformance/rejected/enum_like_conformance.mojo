@fieldwise_init
struct S(EnumLike):
    var a: Int


def main():
    var s = S(1)
    print(s.a)
