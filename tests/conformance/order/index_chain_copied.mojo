struct Table(Movable):
    var name: Int
    var items: List[Int]

    def __init__(out self, name: Int, var items: List[Int]):
        self.name = name
        self.items = items^

    def __deinit__(deinit self):
        print("del", self.name)


def start(k: Int) -> Int:
    print("start", k)
    return k


def main():
    var a = Table(1, [10, 11])
    var b = Table(2, [1, 0])
    var c = Table(3, [1, 0])
    var d = Table(4, [1, 0])
    print(a.items[b.items[c.items[d.items[start(1)].copy()].copy()].copy()].copy())
