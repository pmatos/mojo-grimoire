@fieldwise_init
struct Item(ImplicitlyCopyable):
    var value: Int

    def compare(ref self, other: Self):
        print(self.value == other.value)


def compare_twice(ref source: Item):
    ref first = source
    ref second = first
    second.compare(source)


def main():
    var item = Item(7)
    compare_twice(item)
