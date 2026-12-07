@fieldwise_init
struct Item(ImplicitlyCopyable):
    var value: Int

    def compare(ref self, other: Self):
        print(self.value == other.value)


def main():
    var item = Item(1)
    item.compare(item)
