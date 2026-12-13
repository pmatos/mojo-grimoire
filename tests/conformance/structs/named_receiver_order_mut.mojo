@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(out r: Int, mut t: T, k: Int):
        t.n += k
        r = t.n + k

    def __del__(deinit self):
        print(self.n)

def arg(x: Int) -> Int:
    print(x)
    return x


def main():
    var u = T(7)
    var v = T(8)
    print(u.swap(arg(2)), T.swap(v, arg(3)))
