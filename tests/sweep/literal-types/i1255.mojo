@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def __bool__(self, out r: Bool):
        print("bool", self.n)
        r = self.n != 0


def main():
    var a = T(0)
    var b = T(2)
    var c = a or b
    var d = b and a
    print(c.n, d.n)
