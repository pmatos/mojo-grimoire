@fieldwise_init
struct Item(ImplicitlyCopyable):
    var value: Int


def inspect(ref a: Item, b: Item):
    print(a.value + b.value)


def forward(ref item: Item):
    inspect(item, item)


def borrow(item: Item):
    forward(item)


def main():
    var item = Item(1)
    borrow(item)
