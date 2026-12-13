struct Table(Movable):
    var name: Int
    var items: List[Int]

    def __init__(out self, name: Int, var items: List[Int]):
        self.name = name
        self.items = items^

    def __deinit__(deinit self):
        print("del", self.name)


struct Index(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del index", self.n)


def main():
    var a = Table(1, [10, 11])
    var b = Table(2, [1, 0])
    var i = Index(1)
    print(a.items[b.items[i.n]])
    var c = Table(3, [20, 21])
    var e = Table(4, [1, 0])
    var j = Index(0)
    print(c.items[e.items[j.n].copy()].copy())
