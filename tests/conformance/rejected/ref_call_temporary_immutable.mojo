# A field of a reference into a temporary may not be assigned (#83).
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
    sd(md(7)).a = arg(8)
    print("end")
