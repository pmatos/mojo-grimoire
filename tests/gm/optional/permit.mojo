@fieldwise_init
struct Permit(Movable):
    var number: Int

    def __deinit__(deinit self):
        print("expired", self.number)


def inspect(var permit: Optional[Permit]):
    if permit:
        print("valid", permit.value().number)
    else:
        print("missing")


def main():
    var permit = Permit(73)
    var issued = Optional[Permit](permit^)
    inspect(issued^)
    inspect(None)
