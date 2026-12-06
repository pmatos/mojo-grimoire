struct Item(Movable):
    var value: Int

    def __init__(out self, value: Int):
        self.value = value
        inspect(self, self)


def inspect(ref a: Item, b: Item):
    print(a.value + b.value)


def main():
    var item = Item(2)
    print(item.value)
