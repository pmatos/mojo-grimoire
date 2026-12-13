trait Resettable:
    def reset(mut self):
        ...


@fieldwise_init
struct Timer(Resettable):
    var ticks: Int

    def reset(mut self):
        self.ticks = 0


def main():
    var elapsed = Timer(37)
    print(elapsed.ticks)
    elapsed.reset()
    print(elapsed.ticks)
