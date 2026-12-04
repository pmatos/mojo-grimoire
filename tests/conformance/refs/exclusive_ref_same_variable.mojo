@fieldwise_init
struct Item(Movable):
    var value: Int


def both(ref a: Item, ref b: Item):
    print(a.value + b.value)


def main():
    var item = Item(1)
    both(item, item)
