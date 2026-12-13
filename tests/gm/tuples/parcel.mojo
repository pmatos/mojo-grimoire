@fieldwise_init
struct Parcel(Movable):
    var number: Int

    def __deinit__(deinit self):
        print("unloaded", self.number)


def load(var first: Parcel, var second: Parcel) -> Tuple[Parcel, Parcel]:
    return (first^, second^)


def main():
    var pallet = load(Parcel(17), Parcel(21))
    print("loaded", pallet[0].number, pallet[1].number)
    print("done")
