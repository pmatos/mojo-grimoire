@fieldwise_init
struct Part(Movable):
    var id: Int

    def __del__(deinit self):
        print("done", self.id)


def select(var base: Part, count: Int) -> Int:
    for i in range(count):
        var next = Part(i)
        if i == 1:
            return base.id + next.id
        print("skipped", i)
    return -1


def main():
    print(select(Part(17), 0))
    print(select(Part(23), 3))
