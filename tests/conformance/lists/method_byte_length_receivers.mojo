@fieldwise_init
struct Box(Movable):
    var items: List[Int]

    def size(self) -> Int:
        return self.items.byte_length()


def borrowed(xs: List[Int]):
    print(xs.byte_length())


def owned(var xs: List[Int]):
    xs.append(2)
    print(xs.byte_length())


def make() -> List[Int]:
    return [1, 2]


def grow(mut xs: List[Int], n: Int):
    xs.append(n)
    print(n)


def kind(x: Int):
    print("Int")


def kind(x: Bool):
    print("Bool")


def main():
    var xs: List[Int] = [1]
    borrowed(xs)
    var made = make()
    var copied = made.copy()
    var moved = copied^
    print(made.byte_length(), moved.byte_length())
    var box = Box([1, 2, 3])
    print(box.size(), box.items.byte_length())
    var m: List[List[Int]] = [[1]]
    ref r = m[0]
    print(r.byte_length(), m.byte_length())
    grow(xs, xs.byte_length())
    kind(xs.byte_length())
    var sizes: List[Int] = [xs.byte_length()]
    print(sizes[0], sizes == [xs.byte_length()])
    print(box^.items.byte_length())
    owned(xs^)
