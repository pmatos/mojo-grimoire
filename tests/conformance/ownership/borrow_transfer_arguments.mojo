@fieldwise_init
struct S(Movable):
    var k: Int

    def value(self) -> Int:
        return self.k

    def peek(ref self) -> Int:
        return self.k


def rd(s: S) -> Int:
    return s.k


def view(ref s: S) -> Int:
    return s.k


def main():
    var s = S(7)
    print(rd(s^))
    print(view(s^))
    print(s^.value())
    print(s^.peek())
    print(s.k)
