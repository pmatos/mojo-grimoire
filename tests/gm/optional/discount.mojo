def rate(member: Bool) -> Optional[Int]:
    if member:
        return 15
    return None


def price(cents: Int, discount: Optional[Int]) -> Int:
    if discount:
        return cents * (100 - discount.value()) // 100
    return cents


def main():
    print(price(3200, rate(True)))
    print(price(3200, rate(False)))
