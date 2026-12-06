@fieldwise_init
struct Item(ImplicitlyCopyable):
    var value: Int

    def compare(ref self, other: Self):
        print(self.value == other.value)


def fixed(item: Item) -> ref[item] Item:
    return item


def compare(ref first: Item, other: Item):
    print(first.value == other.value)


def forward(ref item: Item):
    compare(fixed(item), item)


def main():
    var item = Item(7)
    forward(item)
