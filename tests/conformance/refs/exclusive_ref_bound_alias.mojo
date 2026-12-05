@fieldwise_init
struct Item(ImplicitlyCopyable):
    var value: Int


def inspect(ref a: Item, b: Item):
    print(a.value + b.value)


def main():
    var item = Item(1)
    ref alias = item
    inspect(alias, item)
