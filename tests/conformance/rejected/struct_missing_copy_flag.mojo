@fieldwise_init
struct S(Movable):
    var x: Int


def main():
    var s = S(1)
    print(s.__unsafe_is_trivially_copyable)
