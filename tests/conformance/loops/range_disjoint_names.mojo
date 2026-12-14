@fieldwise_init
struct Item(Movable):
    var n: Int

    def __del__(deinit self):
        print("drop", self.n)


def main():
    if True:
        var count = Item(17)
        print(count.n)
    for count in range(2): print(count)
    for spare in range(1): pass
    var spare = Item(23)
    print(spare.n)
