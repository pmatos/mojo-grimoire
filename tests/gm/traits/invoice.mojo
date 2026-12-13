trait Billable:
    def cents(self) -> Int:
        ...


@fieldwise_init
struct Session(Billable):
    var minutes: Int

    def cents(self) -> Int:
        return 12 * self.minutes


@fieldwise_init
struct Parcel(Billable):
    var grams: Int

    def cents(self) -> Int:
        return 200 + self.grams // 10


def total[T: Billable](item: T, count: Int) -> Int:
    return item.cents() * count


def main():
    print(total(Session(30), 2))
    print(total(Parcel(150), 3))
