@fieldwise_init
struct Item(Movable):
    var value: Int

    def __deinit__(deinit self):
        print("drop", self.value)


def pick(ref a: Item, ref b: Item, first: Bool) -> ref[a, b] Item:
    if first:
        return a
    return b


def read_value(ref item: Item) -> Int:
    return item.value


def main():
    var left = Item(5)
    var right = Item(6)
    ref candidate = pick(left, right, True)
    print(read_value(pick(candidate, left, False)))
