@fieldwise_init
struct Odometer(Copyable):
    var distance: Int

    def advance(mut self, meters: Int):
        self.distance += meters


def main():
    var trip = Odometer(0)
    trip.advance(600)
    var checkpoint = trip.copy()
    trip.advance(150)
    print(checkpoint.distance, trip.distance)
