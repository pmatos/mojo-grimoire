# A temporary that a returned reference points into lives to its last use (#83).
struct D(Movable):
    var a: Int

    def __init__(out self, a: Int):
        self.a = a

    def __del__(deinit self):
        print("del", self.a)


def md(x: Int) -> D:
    return D(x)


def sd(ref d: D) -> ref[d] D:
    print("sd")
    return d


def arg(x: Int) -> Int:
    print("arg", x)
    return x


def main():
    print(sd(md(1)).a, arg(2))
    print(sd(md(3)).a + sd(md(4)).a)
    if sd(md(5)).a == 5:
        print("five")
    ref r = sd(md(6)).a
    print("x")
    print(r)
    print("end")
