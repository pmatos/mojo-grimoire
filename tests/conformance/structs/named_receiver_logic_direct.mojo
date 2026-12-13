@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def __bool__(out r: Bool, t: T):
        print("bool", t.n)
        r = t.n != 0


def main():
    var a = T(0)
    var b = T(2)
    print(a.__bool__(), T.__bool__(b))
