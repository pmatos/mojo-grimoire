@fieldwise_init
struct Item(ImplicitlyCopyable):
    var value: Int


def inspect(ref xs: List[Item], item: Item):
    print(item.value)


def main():
    var xs: List[Item] = [Item(1)]
    inspect(xs, xs[0])
