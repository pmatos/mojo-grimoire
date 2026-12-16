# A temporary that a returned reference points into lives to its last use (#83).
struct D(Movable):
    var a: Int

    def __init__(out self, a: Int):
        self.a = a

    def __deinit__(deinit self):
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
    print(arg(7), sd(md(8)).a)
    var take_it = arg(1) == 1
    print(not take_it and sd(md(9)).a == 0)
    print(take_it and sd(md(10)).a == 10)
    var i = 0
    while sd(md(i)).a < 2:
        i += 1
        print(i)
    print("end")
