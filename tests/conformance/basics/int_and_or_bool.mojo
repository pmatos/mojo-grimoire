@fieldwise_init
struct S(ImplicitlyCopyable):
    var n: Int

    def __bool__(self) -> Bool:
        print("bool", self.n)
        return self.n != 0


def both(a: Int, b: Bool) -> Bool:
    return a and b


def keep(b: Bool) -> Bool:
    return b


def main():
    var x = 1
    var b = False
    print(x and b, b and x, x or b, b or x)
    var r = x and b
    print(r)
    print(True and 1, 0 or False)
    print(x or b and x, not x or b)
    print(both(2, True), keep(x and b), keep(not x))
    var s = S(0)
    print(x and s)
    print(s or x)
    var t = S(1)
    var k = 0
    print(t and k and t)
