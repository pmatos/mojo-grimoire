@fieldwise_init
struct Item(Movable):
    var value: Int

    def __deinit__(deinit self):
        both(self, self)


def both(ref a: Item, ref b: Item):
    print(a.value * b.value)


def main():
    var item = Item(2)
    print(item.value)
