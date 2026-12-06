@fieldwise_init
struct Item(ImplicitlyCopyable):
    var value: Int


def both(ref a: Item, ref b: Item):
    print(a.value + b.value)


def inspect(ref a: Item, b: Item):
    print(a.value + b.value)


def borrow(item: Item):
    both(item, item)
    inspect(item, item)


def main():
    var item = Item(1)
    borrow(item)
