# A list method reads a subscript of a struct with a setter once all of its
# arguments are evaluated, like any other call.
struct I(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def __getitem__(self, i: Int) -> Int:
        print("get", i, self.n)
        return i

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v

    def bump(mut self) -> Int:
        self.n += 1
        print("bump", self.n)
        return 1


def say(i: Int) -> Int:
    print("say", i)
    return i


def main():
    var xs: List[Int] = [1, 2, 3]
    var r = I(5)
    xs.insert(r[1], say(7))
    print(xs)
    xs.insert(r[1], r.bump())
    print(xs)
    var q = I(8)
    xs.resize(q[2], say(4))
    print(xs)
    var s = I(9)
    xs.append(s[6])
    print(xs)
    var t = I(10)
    for i in range(t[2]):
        print(i)
    print("end")
