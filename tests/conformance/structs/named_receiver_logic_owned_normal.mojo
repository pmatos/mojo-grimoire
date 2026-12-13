@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def __bool__(var t: T) -> Bool:
        print("bool", t.n)
        return t.n != 0


def main():
    var a = T(0)
    var b = T(2)
    var c = a or b
    var d = b and a
    print(c.n, d.n)
