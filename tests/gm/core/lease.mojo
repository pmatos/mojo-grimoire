@fieldwise_init
struct Lease(Movable):
    var slot: Int

    def send(self, bytes: Int):
        print("sent", bytes, "on", self.slot)

    def __deinit__(deinit self):
        print("released", self.slot)


def upload(var channel: Lease):
    channel.send(128)
    channel.send(64)
    print("done")


def main():
    var channel = Lease(3)
    upload(channel^)
    print("idle")
