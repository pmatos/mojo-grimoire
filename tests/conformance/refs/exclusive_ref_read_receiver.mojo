@fieldwise_init
struct Item(ImplicitlyCopyable):
    var value: Int

    def peek(self, ref other: Item):
        print(self.value + other.value)


def main():
    var item = Item(1)
    item.peek(item)
